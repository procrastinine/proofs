import Kpz.ThermalCurrent.VertexShiftLocal

/-!
# Comparing two placements in one longer interval
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
open Filter Topology

namespace Kpz.ThermalTransport

variable {d n k l s r t : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d} [NeZero d] {η : Bond d} {β : ℝ}

namespace Auxiliary


lemma pad_tail [Nonempty α] (R : Gate α d) (hk : k ≤ n) :
    pad (n+1) 1 (tailRow (n:=n) R k) = tailRow R (k+1) := by
  have ha := Nat.add_sub_of_le hk
  rw [tailRow,tailRow,show n+1-(k+1)=n-k by omega,
    ←pad_full R (show k+(n-k) ≤ n from ha.le),pad_nested_joint (by omega) ha.le,
    pad_full R (by omega),add_comm 1]

lemma pad_head [Nonempty α] (R : Gate α d) (hk : k ≤ n) :
    pad (n+1) 0 (R.Uk (r:=n) k) = R.Uk k := by
  rw [←pad_prefix R hk,pad_nested_joint (by omega) (show 0+k ≤ n by omega),zero_add,pad_prefix R (by omega)]

lemma pad_turn (hk : k+l ≤ n) (X Y : Joint α d l) :
    pad n k (turnBy Y X) = turnBy (pad n k Y) (pad n k X) := by
  rw [turnBy,pad_mul _ _ hk,pad_mul _ _ hk,pad_star]
  rfl

def inset (b : Bool) (n : ℕ) := if b then n+3 else n+2

lemma inset_fits (b : Bool) (n : ℕ) : inset b n ≤ edges n+1 := by
  cases b <;> simp [inset,edges]
  omega

lemma pad_outside [Nonempty α] (R : Gate α d) (b : Bool) (n : ℕ) :
    pad (edges n+2) (addStart b) (outward R (!b) (inset b n) : Joint α d (edges n+1)) =
      outward R (!b) (n+3) := by
  cases b
  · exact pad_tail R (inset_fits false n)
  · change pad _ 0 (R.Uk (r:=edges n+1) (n+3))ᴴ = _
    rw [pad_star,pad_head R (show n+3 ≤ edges n+1 from inset_fits true n)]
    rfl

end Auxiliary

namespace Train

variable [Nonempty α] {U : Train η R}

lemma FixedEnds.extra_cut (h : U.FixedEnds) (b : Bool) (n : ℕ) (β : ℝ)
    (X : Joint α d (edges n+1)) :
    gibbs (free η (Fin d × α) (edges n) + eA2 α (extraTerm η b (edges n)) +
      eB2 (Fin d) (U.C (edges n) (!b))) β
        (eB2 (Fin d) (turnBy (outward R (!b) (inset b n)) X)) =
      gibbs (U.cut (edges n+1) (n+3)) β (pad (edges n+2) (addStart b) X) := by
  rw [h.addSite_expect,pad_turn (oldFit _ _),pad_outside]
  have hk : n+3 ≤ edges n+2 := by unfold edges; omega
  have hu := outward_unit (n:=edges n+2) R (!b) (n+3)
  rw [turnBy_gibbs hu β (U.cut _ _),U.to_boundary _ hk]

lemma FixedEnds.extend_cut (h : U.FixedEnds) (b : Bool) (β : ℝ) {A : CutSeries α d}
    (ha : LocalCut A) :
    Tendsto (fun n => gibbs (U.cut (edges n+1) (n+3)) β (pad (edges n+2) (addStart b) (A n))
      - gibbs (U.cut (edges n) (inset b n)) β (A n)) atTop (𝓝 0) := by
  obtain ⟨r,hr⟩ := ha.support
  obtain ⟨M,hM⟩ := ha.bound
  let Y (n : ℕ) := turnBy (outward R (!b) (inset b n)) (A n)
  have hs : ∀ᶠ n in atTop, Separated b n (r+1) (Y n) := by
    filter_upwards [hr] with n hn
    have hv := hn.weaken (Nat.le_succ r)
    cases b
    · exact hv.tail R (k:=n+2) (by omega)
    · exact hv.head R (k:=n+3) (by omega)
  have hy : ∀ᶠ n in atTop, ‖Y n‖ ≤ M := by
    filter_upwards [hM] with n hn using (turnBy_norm (outward_unit _ _ _) _).trans hn
  have ht := remove_opposite η β b (fun n => extraBound η b (edges n))
    (fun n => U.local_term (edges n) (!b)) hs hy
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Y]
  rw [h.extra_cut]
  have hu := outward_unit (n:=edges n+1) R (!b) (inset b n)
  rw [turnBy_gibbs hu β (U.cut _ (inset b n)),U.to_boundary _ (inset_fits b n)]

end Train
end Kpz.ThermalTransport
