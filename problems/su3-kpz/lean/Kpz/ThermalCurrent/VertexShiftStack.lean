import Kpz.ThermalCurrent.VertexShiftRow

/-!
# Translating a finite cut commutes with either insertion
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

lemma advance_right_end (R : Gate α d) (S : Gate γ d) (X : Joint γ d (edges n+1)) :
    turnBy ((R.stack S).Rg (cutIndex n))ᴴ (includeRight R (n+3) X) =
      includeRight R (n+2) (turnBy (S.Rg (cutIndex n))ᴴ X) := by
  have ht : tailRow R (n+2) = tailRow R (n+3) * R.Rg (cutIndex n) := by
    have hk : n+2 < edges n+1 := (cutIndex n).isLt
    rw [tail_split R (Nat.le_succ _) hk,show n+3-(n+2)=1 by omega,
      Gate.Pk,Gate.Pk,dite_eq_left hk,Matrix.mul_one]
    rfl
  have hc : Commute (eA2 γ (tailRow R (n+3))) (eB2 α (S.Rg (cutIndex n))) := by
    refine gates_first R _ _ fun i hi => (S.comm_Rg_of_ne ?_).1
    intro e
    have he : i.val = n+2 := congrArg Fin.val e
    omega
  rw [includeRight_apply,includeRight_apply,←turnBy_right,eB2_conjTranspose,
    Gate.stack_Rg,turnBy_comp,turnBy_comp,←conjTranspose_mul,←conjTranspose_mul,
    ht,map_mul,←Matrix.mul_assoc,hc.eq,Matrix.mul_assoc]

lemma advance_left_end (R : Gate α d) (S : Gate γ d) (X : Joint α d (edges n+1)) :
    turnBy ((R.stack S).Rg (cutIndex n))ᴴ (includeLeft S (n+3) X) =
      includeLeft S (n+2) (turnBy (R.Rg (cutIndex n))ᴴ X) := by
  have ht : S.Uk (n+3) = S.Rg (cutIndex n) * S.Uk (n+2) :=
    S.Uk_succ (cutIndex n).isLt
  have hu := right_unit (α:=α) (S.Rg_unitary (cutIndex n)).1
  have hh : Commute (eA2 γ (R.Rg (cutIndex n)))ᴴ (eB2 α (S.Uk (n+2))) := by
    rw [←eA2_conjTranspose]
    refine (gates_second S _ (show n+2 ≤ edges n+1 by unfold edges; omega) ?_).symm
    intro i hi
    exact (R.comm_Rg_of_ne (show i ≠ cutIndex n from fun e =>
      (Nat.ne_of_lt hi) (congrArg Fin.val e))).2
  rw [includeLeft_apply,includeLeft_apply,←turnBy_left,eA2_conjTranspose,ht,map_mul,
    Gate.stack_Rg,conjTranspose_mul,turnBy_comp,turnBy_comp,
    Matrix.mul_assoc,← Matrix.mul_assoc _ (eB2 α (S.Rg _)),hu,one_mul,hh.eq]

lemma advanceCut_right (R : Gate α d) (S : Gate γ d)
    {X : Joint γ d (edges n+1)} (ha : Middle n r X) (hr : r ≤ n) :
    advanceCut (R.stack S) n (includeRight R (n+2) X) =
      includeRight R (n+2) (advanceCut S n X) := by
  rw [advanceCut,advance_right R (show n+2 ≤ edges n by unfold edges; omega) ha hr,
    advance_right_end]
  rfl

lemma advanceCut_left (R : Gate α d) (S : Gate γ d)
    {X : Joint α d (edges n+1)} (ha : Middle n r X) (hr : r ≤ n) :
    advanceCut (R.stack S) n (includeLeft S (n+2) X) =
      includeLeft S (n+2) (advanceCut R n X) := by
  rw [advanceCut,advance_left S (show n+2 ≤ edges n by unfold edges; omega) ha hr,
    advance_left_end]
  rfl

end Auxiliary
end Kpz.ThermalTransport
