import Kpz.ThermalCurrent.VertexVariation
import Kpz.ThermalCurrent.VertexContract
import Kpz.ThermalState.MarkEstimate

/-!
# Moving a register generator past one site

At zero rapidity the register matrices appear linearly in each gate.
Only their commutators enter the estimates, so the same estimates
work in the presence of any number of spectator registers.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace Turn

open scoped MatrixOrder ComplexOrder

variable {c : ℂ} {H : Fin N → Matrix α α ℂ} {Z : Fin n → Joint α d n}
    {ε : ℝ} {P : Obs d n} {X : Joint α d n}

def LinearGate (V : Rep G (Fin d)) (H : Fin N → Matrix α α ℂ)
    (c : ℂ) (Z : Fin n → Joint α d n) :=
  ∀ i, Z i = (∑ a, auxHom α _ (H a) * siteHom α _ (loc i (V.T a))) + c • 1

def cost (V : Rep G (Fin d)) := ∑ a, ‖V.T a‖

theorem cost_nonneg (V : Rep G (Fin d)) : 0 ≤ cost V := sum_nonneg (fun _ _ => norm_nonneg _)

theorem LinearGate.off (h : LinearGate V H c Z) {i j : Fin n} (hij : i ≠ j) :
    VertexOff V i (Z j) := by
  rw [h j]
  refine VertexOff.add (VertexOff.sum fun b _ => (VertexOff.aux V i (H b)).mul ?_)
    (VertexOff.smul (fun _ => Commute.one_left _) _)
  intro a
  exact Commute.map (show Commute (loc j (V.T b)) (loc i (V.T a)) from
    loc_comm (Ne.symm hij) _ _) (siteHom α _)

variable [NeZero d]

theorem LinearGate.off_bound (h : LinearGate V H c Z) {i : Fin n}
    (hx : VertexOff V i X)
    (hb : ∀ a, ‖adM X (auxHom α _ (H a))‖ ≤ ε) :
    ‖adM X (Z i)‖ ≤ ε * cost V := by
  rw [h i,map_add,map_smul,ad_eq_zero (Matrix.mul_one X |>.trans (Matrix.one_mul X).symm),
    smul_zero,add_zero,map_sum,cost,mul_sum]
  refine norm_sum_le_of_le _ fun a _ => ?_
  rw [ad_mul,ad_eq_zero (hx a).eq,Matrix.mul_zero,add_zero]
  exact (norm_mul_le _ _).trans (mul_le_mul (hb a)
    ((norm_siteHom _ _).trans (Kpz.Experiment.norm_loc_op_le _ _)) (norm_nonneg _)
    ((norm_nonneg _).trans (hb a)))


theorem LinearGate.aux_bound (h : LinearGate V H c Z)
    (hc : ∀ a b, ‖adM (H a) (H b)‖ ≤ ε) (a : Fin N) (i : Fin n) :
    ‖adM (auxHom α _ (H a)) (Z i)‖ ≤ ε * cost V := by
  refine h.off_bound (VertexOff.aux V i _) fun b => ?_
  have he : adM (auxHom α (Cfg d n) (H a)) (auxHom α _ (H b)) =
      auxHom α _ (adM (H a) (H b)) := by simp only [ad_apply,map_sub,map_mul]
  rw [he]
  exact (norm_register _).trans (hc a b)

theorem LinearGate.gate_bound (h : LinearGate V H c Z)
    (hc : ∀ a b, ‖adM (H a) (H b)‖ ≤ ε) (i j : Fin n) (hij : i ≠ j) :
    ‖adM (Z j) (Z i)‖ ≤ ε * cost V * cost V := by
  refine h.off_bound (h.off hij) fun a => ?_
  rw [ad_skew,norm_neg]
  exact h.aux_bound hc a j

end Turn
end Kpz.ThermalCurrent
