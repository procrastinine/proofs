module

public import Mbl.Counting.CorrectionCost

/-!
# The time average of transfer variance

The triangular time average of the two-measurement variance converges
to twice the squared distance from the charge to the commutant. The
argument is at fixed volume and allows arbitrary energy degeneracies.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting

open Finset Matrix Mbl.TraceBasis Mbl.Memory Filter Topology
open scoped Matrix.Norms.L2Operator

/-- Time sampling with density 2(T−t)/T² on [0,T]. -/
def triangular (f : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, 2 * (T - t) / T ^ 2 * f t

private lemma triangular_error {f : ℝ → ℝ} {L B T : ℝ} (hf : Continuous f)
    (he : ∀ u > 0, |(∫ t in (0 : ℝ)..u, f t) - u * L| ≤ B) (hT : 0 < T) :
    |triangular f T - L| ≤ 2 * B / T := by
  let F (u : ℝ) := ∫ t in (0 : ℝ)..u, f t
  have hF (u : ℝ) : HasDerivAt F (f u) u :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun u => (hF u).continuousAt
  have hp : (∫ t in (0 : ℝ)..T, (T - t) * f t) = ∫ u in (0 : ℝ)..T, F u := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun t => T - t) (u' := fun _ => -1) (v := F) (v' := f)
      (fun x _ => (hasDerivAt_id' x).const_sub T) (fun x _ => hF x)
      intervalIntegrable_const (hf.intervalIntegrable 0 T)
    have h0 : F 0 = 0 := by simp [F]
    simpa only [sub_self, zero_mul, h0, mul_zero, sub_zero, neg_one_mul,
      intervalIntegral.integral_neg, zero_sub, neg_neg] using h
  have hi : triangular f T - L =
      2 / T ^ 2 * ∫ u in (0 : ℝ)..T, F u - u * L := by
    have hw (t : ℝ) : 2 * (T - t) / T ^ 2 * f t = 2 / T ^ 2 * ((T - t) * f t) := by ring
    unfold triangular
    simp_rw [hw]
    rw [intervalIntegral.integral_const_mul, hp,
      intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
        ((show Continuous (fun u : ℝ => u * L) by fun_prop).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, integral_id]
    field_simp
    ring
  have hb : |∫ u in (0 : ℝ)..T, F u - u * L| ≤ B * T := by
    rw [← Real.norm_eq_abs]
    conv_rhs => rw [← abs_of_pos hT, ← sub_zero T]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le hT.le] at hx
    rw [Real.norm_eq_abs]
    exact he x hx.1
  rw [hi, abs_mul, abs_of_pos (by positivity : 0 < 2 / T ^ 2)]
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 / T ^ 2)).trans_eq ?_
  field_simp

variable {K I : Type*} [Fintype K] [DecidableEq K] [Fintype I]
    {P : I → Matrix K K ℂ} {H : Matrix K K ℂ}

theorem correction_error (hH : H.IsHermitian) (hp : Projective P) (m : I → ℝ)
    {T : ℝ} (hT : 0 < T) :
    |triangular (variance P m H) T - 2 * correctionCost hH (charge P m) ^ 2| ≤
      4 * inverseMoment hH.eigenvalues (coords hH.eigenvectorUnitary (charge P m)) / T := by
  have hM := charge_hermitian hp m
  have hU := hH.eigenvectorUnitary.property
  have hE := coords_spectral hH
  have hc : Continuous (corr H (charge P m)) := by
    rw [funext (corr_eq_cos_sum hU hE hM)]
    fun_prop
  rw [funext (variance_corr hH hp m), correctionCost_sq, show (4 : ℝ) = 2 * 2 by norm_num,
    mul_assoc 2 2]
  refine triangular_error (by fun_prop) ?_ hT
  intro u hu
  have h := mul_le_mul_of_nonneg_left (meanCorr_error hU hE hM hu) hu.le
  rw [mul_div_cancel₀ _ hu.ne', ← abs_of_pos hu, ← abs_mul] at h
  rw [abs_of_pos hu, meanCorr, mul_sub, mul_div_cancel₀ _ hu.ne'] at h
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, plateau]
  convert mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2) using 1
  rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul, ← abs_neg (2 * _)]
  congr 1
  ring

/-- At fixed volume the entire time-averaged variance is determined by
the cost of the best conserved correction. -/
theorem correction_limit (hH : H.IsHermitian) (hp : Projective P) (m : I → ℝ) :
    Tendsto (triangular (variance P m H)) atTop
      (𝓝 (2 * correctionCost hH (charge P m) ^ 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds
      (x := 4 * inverseMoment hH.eigenvalues (coords hH.eigenvectorUnitary (charge P m)))).div_atTop
      tendsto_id)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [Real.norm_eq_abs]
  exact correction_error hH hp m hT

/-- Exact transfer identity, all-time bound and triangular long-time limit. -/
theorem correction (hH : H.IsHermitian) (hp : Projective P) (m : I → ℝ) :
    (∀ t, variance P m H t = hsSq (orbit H (charge P m) t - charge P m) ∧
      variance P m H t ≤ 4 * correctionCost hH (charge P m) ^ 2) ∧
    Tendsto (triangular (variance P m H)) atTop
      (𝓝 (2 * correctionCost hH (charge P m) ^ 2)) :=
  ⟨fun t => ⟨variance_eq hH hp m t, variance_le hH hp m t⟩, correction_limit hH hp m⟩

end Mbl.Counting
