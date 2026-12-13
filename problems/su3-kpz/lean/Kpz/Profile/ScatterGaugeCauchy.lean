import Kpz.Profile.ScatterContinuumScale

/-!
# Moments of the angular Green kernel

After rapidity is divided by the width, the first moment of the
temporal density involves just two rational integrals. Integrating
the derivative of x/(1+4x²)^m gives both from the Cauchy integral.
-/
noncomputable section
open Set Filter Topology Real MeasureTheory
open scoped ContDiff
namespace Kpz.Profile.Gauge
open Scatter Scatter.Cell

variable {d : ℕ} [NeZero d] {C : Cutoff} {ε r s v : ℝ}

def cauchyPower (m : ℕ) (v : ℝ) := ((1+(2*v)^2)^m)⁻¹

lemma cauchy_integrable {m : ℕ} (hm : 1 ≤ m) : Integrable (cauchyPower m) := by
  refine (integrable_inv_one_add_mul_sq (by norm_num : (2:ℝ) ≠ 0)).mono'
    (by unfold cauchyPower;fun_prop) (.of_forall fun v => ?_)
  unfold cauchyPower
  rw [Real.norm_of_nonneg (by positivity)]
  apply inv_anti₀ (by positivity)
  simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ 1+(2*v)^2 by linarith [sq_nonneg (2*v)]) hm

private lemma cauchy_boundary {m : ℕ} (hm : 1 ≤ m) (v : ℝ) :
    ‖v*cauchyPower m v‖ ≤ 1/|v| := by
  rw [Real.norm_eq_abs,abs_mul,cauchyPower,abs_of_nonneg (by positivity : 0 ≤ ((1+(2*v)^2)^m)⁻¹)]
  by_cases hv : v = 0
  · simp [hv]
  rw [←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (abs_pos.mpr hv),one_mul,←sq,sq_abs]
  exact (show v^2 ≤ (1+(2*v)^2)^1 by nlinarith).trans
    (pow_le_pow_right₀ (by linarith [sq_nonneg (2*v)]) hm)

lemma cauchy_recursion {m : ℕ} (hm : 1 ≤ m) :
    2*(m:ℝ)*(∫ v, cauchyPower (m+1) v) = (2*m-1:ℝ)*(∫ v, cauchyPower m v) := by
  let D := fun v => 2*(m:ℝ)*cauchyPower (m+1) v - (2*m-1:ℝ)*cauchyPower m v
  have h (v : ℝ) : HasDerivAt (fun u => u * cauchyPower m u) (D v) v := by
    have h₀ : 1+(2*v)^2 ≠ 0 := by positivity
    have h₁ := ((((hasDerivAt_id' v).const_mul (2:ℝ)).pow 2).const_add 1).pow m
    refine ((hasDerivAt_id' v).mul (h₁.inv (pow_ne_zero m h₀))).congr_deriv ?_
    simp only [D,cauchyPower,Pi.inv_apply,Pi.pow_apply]
    rw [pow_succ _ m]
    have he : (1+(2*v)^2)^(m-1) = (1+(2*v)^2)^m/(1+(2*v)^2) :=
      (eq_div_iff h₀).mpr (by rw [←pow_succ,Nat.sub_add_cancel hm])
    rw [he]
    field_simp
    ring
  have hi := (cauchy_integrable (Nat.one_le_iff_ne_zero.mpr (Nat.succ_ne_zero m))).const_mul
    (2*(m:ℝ))
  have hj := (cauchy_integrable hm).const_mul (2*m-1:ℝ)
  have he := integral_of_hasDerivAt_of_tendsto h (hi.sub hj)
    (squeeze_zero_norm (cauchy_boundary hm) (tendsto_const_nhds.div_atTop tendsto_abs_atBot_atTop))
    (squeeze_zero_norm (cauchy_boundary hm) (tendsto_const_nhds.div_atTop tendsto_abs_atTop_atTop))
  unfold D at he
  rw [integral_sub hi hj,integral_const_mul,integral_const_mul,sub_zero] at he
  exact sub_eq_zero.mp he

def greenMoment (m : ℕ) (v : ℝ) := v^2 / (v^2+1/4)^m

lemma greenMoment_integrals :
    Integrable (greenMoment 3) ∧ Integrable (greenMoment 4) ∧
    (∫ v, greenMoment 3 v) = π ∧ (∫ v, greenMoment 4 v) = 2*π := by
  have h₁ : (∫ v, cauchyPower 1 v) = π/2 := by
    simp [cauchyPower,integral_univ_inv_one_add_mul_sq]
  have h₂ := cauchy_recursion (m := 1) le_rfl
  have h₃ := cauchy_recursion (m := 2) (by decide)
  have h₄ := cauchy_recursion (m := 3) (by decide)
  norm_num at h₂ h₃ h₄
  have he : greenMoment 3 = fun v => 16 * (cauchyPower 2 v-cauchyPower 3 v) := by
    funext v
    unfold greenMoment cauchyPower
    field_simp
    ring
  have hf : greenMoment 4 = fun v => 64 * (cauchyPower 3 v-cauchyPower 4 v) := by
    funext v
    unfold greenMoment cauchyPower
    field_simp
    ring
  have hi := cauchy_integrable (by decide : 1 ≤ 2)
  have hj := cauchy_integrable (by decide : 1 ≤ 3)
  have hk := cauchy_integrable (by decide : 1 ≤ 4)
  rw [he,hf,integral_const_mul,integral_const_mul,integral_sub hi hj,integral_sub hj hk]
  exact ⟨(hi.sub hj).const_mul _,(hj.sub hk).const_mul _,by linarith,by linarith⟩

end Kpz.Profile.Gauge
