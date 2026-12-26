import Kpz.ThermalCurrent.VertexLaurentRanked

/-!
# One physical step of the descending product
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Profile Kpz.ThermalRegister

namespace Laurent

variable {β γ δ : Type} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {t k : ℕ}

open Kpz.Yangian.Mixed
open PowerSeries (coeff)

open ShortRoot

open Kpz.Lax Kpz.Profile.Cut Kpz.Rows.Finite

variable {m n : ℕ}

open Kpz.ThermalTransport.Auxiliary

variable [NeZero d] {T : Ladder V h} {Q : RationalSquare V} {u : ℝ}
    {A B D : List (Slot (T.rows Q) α)} {i j r : Slot (T.rows Q) α}


namespace Network

variable {W : Network (T.rows Q)}

open Dressing Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalTransport Kpz.Setting

variable {c : Flows} [NeZero m] {η : Bond (d^m)} {R : Gate α (d^m)} {S : Gate β (d^m)}
    {U : Train η R} {U₁ : Train η S}


open Powers Kpz.ThermalState Filter Topology

variable {a M i r J : ℕ} {b w : ℝ}
    {G' : GibbsLimit η b} {x : G'.form.H} {F : ℕ → G'.form.H →L[ℂ] G'.form.H}
    {Y : Mat (Cfg d (m*2))} {B' : Budget η b}


/-- A common realization in which to compare the physical product, the
tracial sweep and the centered approximation at a given depth. -/
def Realization (W : Network (T.rows Q)) (G' : GibbsLimit η b) (F : ℕ → G'.form.H →L[ℂ] G'.form.H)
    (x : G'.form.H) (Y : Mat (Cfg d (m*2))) (c : Flows) (B' : Budget η b)
    (a M i r : ℕ) (w : ℝ) (J : ℕ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (_ : Nonempty α)
    (R : Gate α (d^m)) (U : Train η R) (L : List (List (Slot (T.rows Q) α)))
    (X : CutSeries α (d^m)),
    W.Coherent L.flatten c U ∧ Ranked a M i r L ∧ U.B ≤ B'.spent i r ∧
    U.Image G' X (rawCut R (W.raw Y L)) (prodOp F (suffix a M i r) x) r (B'.dual r) ∧
    U.Corrected b X r w J (size B'.top a M i r) (B'.dual r) (B'.amount a M i r)

def SmallGate (W : Network (T.rows Q)) (G' : GibbsLimit η b) (F : ℕ → G'.form.H →L[ℂ] G'.form.H)
    (c : Flows) (H : ℝ) (s : ℕ) : Prop :=
  ∃ U₀ : Train η (W.single s m), W.Coherent [bare (T.rows Q) s] c U₀ ∧
    U₀.B ≤ H/s ∧ EntryControl (W.single s m) (H/s) ∧ U₀.Compresses G' (F s)

def RawAt (W : Network (T.rows Q)) (a M r : ℕ) (Y : Mat (Cfg d m)) (H : ℝ) :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (L : List (List (Slot (T.rows Q) α))), Schedule (spacing a r) (copies a r) L →
      L.length ≤ M → normalizedHS (W.raw Y L) ≤ H / (r:ℝ)^(a*L.length)

lemma Realization.step (h : W.Realization G' F x Y c B' a M i r w J)
    (hR : B'.Range a M r J) (hr : W.RawAt a M r Y B'.raw)
    (hi : i < M) (ht : W.SmallGate G' F c B'.gate (levelAt a M i r)) :
    W.Realization G' F x Y c B' a M (i+1) r w J := by
  obtain ⟨α,_,_,_,R,U,L,X,hU,hL,hB,hX,hC⟩ := h
  obtain ⟨U₀,h₀,he,hc,hp⟩ := ht
  let K := copies a r
  let s := levelAt a M i r
  let ε := B'.gate / s
  have hh : U.B + K*ε ≤ B'.spent (i+1) r :=
    (add_le_add hB le_rfl).trans (hR.spend_more i)
  have hg : (U.combine (U₀.stackTrain K)).B ≤ B'.spent (i+1) r := by
    change U.B + (U₀.stackTrain K).B ≤ _
    rw [Train.stackTrain_cost]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg K))).trans hh
  have hf := hR.headroom (i:=i+1) hi
  obtain ⟨X',hp',hc'⟩ := stack_insert hU h₀ hC hX (hR.ready i) he hc (hh.trans hf)
    hp (copies_pos a hR.radius)
  have hh' := hU.addColumns h₀ K
  have hL' := hL.prepend hR.radius hi rfl rfl hh'.split
  refine ⟨α × Regs ((T.rows Q).Carrier s) K,inferInstance,inferInstance,inferInstance,_,
    U.combine (U₀.stackTrain K),addColumns L s K,X',hh',hL',hg,?_,?_⟩
  · rw [raw_addColumns,suffix_step a r hi,prodOp]
    exact hp'
  have hn := hr (addColumns L s K) hL'.schedule (hL'.length.le.trans hi)
  rw [hL'.length,raw_addColumns] at hn
  have hM := hp'.imaginary.norm (hg.trans hf)
    (rawCut_middle _ _) (fun n => (rawCut_hs _ _ n).le.trans hn)
  have hg' := hR.price_le hi
  exact (hc'.enlarge ((add_le_add (add_le_add le_rfl hg') hg').trans
    (B'.amount_succ a M i r).ge)).update hM (hR.update hi)

end Network
end Laurent
end Kpz.ThermalCurrent
