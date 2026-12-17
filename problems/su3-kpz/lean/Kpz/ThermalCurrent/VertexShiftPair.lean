import Kpz.ThermalCurrent.VertexShiftPlace

/-!
# The action of either insertion on a bare two-site input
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


variable [Nonempty α] [Nonempty γ]

lemma pair_first (R : Gate α d) : R.Uk (r:=2) 1 = R.Rg 0 := by
  rw [Gate.Uk_succ _ (show 0 < 2 by decide),Gate.Uk,Matrix.mul_one]
  rfl

lemma pair_tail (R : Gate α d) (n : ℕ) :
    cutPairMap n (tailRow R 1) = R.Pk (n+2) 1 := by
  have hp : (tailRow R 1 : Joint α d 2) = R.Rg (1:Fin 2) := by
    change R.Pk 1 1 = _
    rw [Gate.Pk,Gate.Pk,dite_eq_left (show 1+0 < 2 by decide),Matrix.mul_one]
    rfl
  rw [hp,Gate.Pk,Gate.Pk,dite_eq_left (show n+2+0 < edges n+1 by unfold edges; omega),
    Matrix.mul_one]
  exact pad_gate R (by unfold edges; omega) _ _ (by simp)

lemma pair_head (R : Gate α d) (n : ℕ) :
    cutPairMap n (R.Uk 1) = R.Pk (n+1) 1 :=
  pad_partial R (by unfold edges; omega) (by decide)

lemma pair_insert_left (R : Gate α d) (S : Gate γ d) (n : ℕ)
    (X : Joint α d 2) :
    includeLeft S (n+2) (cutPair R X n) = cutPair (R.stack S) (eA2 γ X) n := by
  have hx : ∀ i : Fin (edges n+1), i.val < n+1 → (SU α i).Comm (cutPair R X n) :=
    fun i hi => pad_site_away (o:=n+1) i (.inl hi) _
  rw [truncate_left S (Nat.le_succ _) (by unfold edges; omega) hx,
    show n+2-(n+1)=1 by omega,← pair_head,cutPair,cutPairMap_first,
    cutPairMap_second,← turnBy_left,cutPair,Gate.stack_Rg,←turnBy_comp,pair_first]
  simp only [turnBy,map_mul,show ∀ Z, cutPairMap (α:=α×γ) (d:=d) n Zᴴ =
      (cutPairMap n Z)ᴴ from fun Z => map_star _ _]

lemma pair_action (R : Gate α d) (S : Gate γ d) (X : Joint γ d 2) :
    turnBy (eA2 γ (tailRow R 1))ᴴ (eB2 α (turnBy (S.Rg 0) X)) =
      turnBy ((R.stack S).Rg 0) (turnBy (eA2 γ R.Ug)ᴴ (eB2 α X)) := by
  have hc := tail_head (n:=2) R S 1
  have hu := left_unit (γ:=γ) (tail_unit (n:=2) R 1).1
  have he := unitary_commute hu (mul_eq_one_comm.mp hu) hc
  rw [←pair_first S,←turnBy_right,turnBy_comm he,←pair_first,head_stack,
    ←tail_mul R (show 1 ≤ 2 by decide),map_mul,conjTranspose_mul,
    ←turnBy_comp,←turnBy_comp,turnBy_restore (mul_eq_one_comm.mp
      (left_unit (γ:=γ) (R.Uk_unitary (r:=2) 1).1))]

lemma pair_insert_right (R : Gate α d) (S : Gate γ d) (n : ℕ)
    (X : Joint γ d 2) :
    includeRight R (n+2) (cutPair S X n) =
      cutPair (R.stack S) (turnBy (eA2 γ R.Ug)ᴴ (eB2 α X)) n := by
  have hx : ∀ i : Fin (edges n+1), n+3 ≤ i.val → (SU γ i).Comm (cutPair S X n) :=
    fun i hi => pad_site_away (o:=n+1) (m:=2) i (.inr hi) _
  rw [truncate_right R (Nat.le_succ _) (by unfold edges; omega) hx,
    show n+3-(n+2)=1 by omega,← pair_tail,cutPair,cutPairMap_first,
    cutPairMap_second,cutPair,←pair_action]
  simp only [turnBy,map_mul,conjTranspose_conjTranspose,
    show ∀ Z, cutPairMap (α:=α×γ) (d:=d) n Zᴴ = (cutPairMap n Z)ᴴ from fun Z => map_star _ _]

end Auxiliary
end Kpz.ThermalTransport
