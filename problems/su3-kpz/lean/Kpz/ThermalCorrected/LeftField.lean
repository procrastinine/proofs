import Kpz.ThermalCorrected.LastField
import Kpz.ThermalCorrected.EdgeOverlap

/-!
# Stability of measurements on the left half of a chain

The field on the last site has exponentially small influence on
any measurement supported to the left of the middle cut. This remains
true for measurements whose norm grows linearly with the length.
-/

noncomputable section
open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalTransport.FiniteRow

variable {d n r : ℕ} [NeZero d] {η : Bond d} {p q : One d} {β t : ℝ}

variable {a : ℕ}

theorem last_field_change (η : Bond d) (β : ℝ) (hp : pᴴ = p)
    (L : Buffer (correctionBound η (β/2))) {ρ : ℝ} (hl : 1/2 ≤ ρ) (hq : L.q⁻¹ ≤ ρ)
    {A : Obs d (n+1)} (ha : Before a A) (hr : a+3*r+1 ≤ n) :
    ‖gibbs (η.HZ 0 (n+1) + loc (Fin.last n) p) β A - gibbs (η.HZ 0 (n+1)) β A‖ ≤
      boundaryPrice L ‖p‖ * ‖A‖ * ρ^r := by
  let P := price η (-β) ‖p‖
  have hP : 0 < P := price_pos η (-β) _
  have hq' := L.qpos
  have hc := L.coeff_pos
  have hρ : 0 < ρ := lt_of_lt_of_le (by norm_num) hl
  have h := (lastField_perturbation hp n).stability η β A (r:=r) (by omega)
    (D:=L.coeff*(2*P)*‖A‖*L.q⁻¹^r)
  rw [free,lastField,← map_add,gibbs_hom] at h
  refine (h ?_).trans ?_
  · intro W hw hw'
    have hW : After (n-r) W := by
      intro j hj
      apply hw
      simp only [offset,endSite,ite_true,Fin.val_last]
      omega
    have hs := finite_decay η univ L le_rfl ha hW (by omega) (t:=r) (Or.inr (by omega))
    rw [← HZ_all] at hs
    have he := commute_separate (Before.weaken ha (by omega : a ≤ n-r)) hW
    rw [show connected (η.HZ 0 (n+1)) β W A = connected (η.HZ 0 (n+1)) β A W by
      rw [connected,connected,he.eq,mul_comm (gibbs _ β W)],inv_pow,← div_eq_mul_inv,
      le_div_iff₀ (pow_pos L.qpos _),mul_right_comm L.coeff]
    exact hs.trans (by unfold P; gcongr)
  · change (2 * (P * (1/2)^r) * ‖A‖ + L.coeff*(2*P)*‖A‖*L.q⁻¹^r) * (2*P) ≤ _
    refine le_trans (b:=(2*(P*ρ^r)*‖A‖+L.coeff*(2*P)*‖A‖*ρ^r)*(2*P)) ?_ ?_
    · gcongr
    · unfold boundaryPrice P
      apply le_of_eq
      ring

omit [NeZero d] in
theorem left_before_cut (q : One d) (k : Fin (n+1)) : Before k.val (left k q) :=
  Avoid.sum _ _ fun i hi => (loc_before i q).weaken (by rw [mem_Iio] at hi; omega)

theorem left_cut_norm (q : One d) (k : Fin (n+1)) :
    ‖left k q‖ ≤ (n+1:ℝ)*‖q‖ := by
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => Kpz.Experiment.norm_loc_op_le i q).trans ?_)
  rw [sum_const,nsmul_eq_mul,Fin.card_Iio]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast k.isLt.le) (norm_nonneg _)

end Kpz.ThermalTransport.FiniteRow
