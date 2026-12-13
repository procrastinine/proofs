module

public import Quench.Rapidities.Phase
public import Quench.Rapidities.Weight

/-!
# Derivative and mass of the critical rapidity phases
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

variable {γ : ℝ}

theorem phaseAngle_odd (γ a : ℝ) : Function.Odd (phaseAngle γ a) := by
  intro x
  by_cases h : γ = 0 <;> simp [phaseAngle,h,neg_div]

theorem phaseDensity_even (γ a : ℝ) : Function.Even (phaseDensity γ a) := by
  intro x
  simp [phaseDensity,rational]

theorem angle_sine (hg : 0 < γ) (ha : 0 < a) (hb : 2*γ*a ≤ π) :
    0 < sin (γ*a) :=
  sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])

theorem hyperbolic_gap (x y : ℝ) :
    cosh (2*x) - cos (2*y) = 2*((cosh x)^2 * (sin y)^2 + (sinh x)^2 * (cos y)^2) := by
  rw [cosh_two_mul,cos_two_mul']
  linear_combination -(cosh x^2 + sinh x^2)*(sin_sq_add_cos_sq y) -
    (sin y^2 - cos y^2)*(cosh_sq_sub_sinh_sq x)

theorem angle_gap (hg : 0 < γ) (ha : 0 < a) (hb : 2*γ*a ≤ π) (x : ℝ) :
    0 < cosh (2*γ*x) - cos (2*γ*a) := by
  rw [mul_assoc,mul_assoc,hyperbolic_gap]
  have hs := angle_sine hg ha hb
  have hp := cosh_pos (γ*x)
  positivity

theorem phaseDensity_nonneg (hg : 0 ≤ γ) (ha : 0 < a) (hb : 2*γ*a ≤ π) (x : ℝ) :
    0 ≤ phaseDensity γ a x := by
  rcases hg.eq_or_lt with h|h
  · rw [← h,phaseDensity_zero,rational]
    positivity
  rw [phaseDensity,ite_eq_right h.ne']
  exact div_nonneg (mul_nonneg hg (sin_nonneg_of_nonneg_of_le_pi (by positivity) hb))
    (mul_pos pi_pos (angle_gap h ha hb x)).le

theorem tanh_scaled_deriv (γ x : ℝ) :
    HasDerivAt (fun x => tanh (γ*x)) (γ / cosh (γ*x)^2) x := by
  have h := (hasDerivAt_id' x).const_mul γ
  have hd := ((hasDerivAt_sinh (γ*x)).comp x h).div
    ((hasDerivAt_cosh (γ*x)).comp x h) (cosh_pos _).ne'
  simp only [tanh_eq_sinh_div_cosh]
  convert hd using 1
  · rfl
  dsimp only [Function.comp_apply]
  congr 1
  linear_combination -γ * cosh_sq_sub_sinh_sq (γ*x)

theorem phaseAngle_deriv (hg : 0 ≤ γ) (ha : 0 < a) (hb : 2*γ*a ≤ π) (x : ℝ) :
    HasDerivAt (phaseAngle γ a) (phaseDensity γ a x) x := by
  rcases hg.eq_or_lt with h|h
  · rw [← h,phaseDensity_zero]
    unfold phaseAngle
    simp only [ite_true]
    convert (((hasDerivAt_id' x).div_const a).arctan.div_const π) using 1
    unfold rational
    field_simp
  have hs := angle_sine h ha hb
  have hc := cosh_pos (γ*x)
  have hd := angle_gap h ha hb x
  unfold phaseAngle
  simp only [phaseDensity,ite_eq_right h.ne']
  convert ((((tanh_scaled_deriv γ x).mul_const (cos (γ*a))).div_const
    (sin (γ*a))).arctan.div_const π) using 1
  rw [tanh_eq_sinh_div_cosh,mul_assoc (2:ℝ) γ a,sin_two_mul,mul_assoc (2:ℝ) γ x,
    hyperbolic_gap]
  field_simp

theorem tanh_scaled_top (hg : 0 < γ) :
    Tendsto (fun x => tanh (γ*x)) atTop (𝓝 1) := by
  have ht := (tendsto_id.const_mul_atTop hg).atTop_div_const pi_pos
  have he := tau_top.comp ht
  simpa only [Function.comp_def,id_eq,tau,mul_div_cancel₀ _ pi_pos.ne'] using he

theorem phaseAngle_top (hg : 0 ≤ γ) (ha : 0 < a) (hb : 2*γ*a ≤ π) :
    Tendsto (phaseAngle γ a) atTop (𝓝 (1/2 - γ*a/π)) := by
  rcases hg.eq_or_lt with h|h
  · have ht := (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_id.atTop_div_const ha)
    have he : π/2/π = (1/2:ℝ) := by field_simp
    rw [← h,zero_mul,zero_div,sub_zero,← he]
    unfold phaseAngle
    simp only [ite_true]
    exact ht.div_const π
  have ht := (continuous_arctan.continuousAt.tendsto.comp
    (((tanh_scaled_top h).mul_const (cos (γ*a))).div_const (sin (γ*a)))).div_const π
  have he : arctan (1 * cos (γ*a) / sin (γ*a)) / π = 1/2 - γ*a/π := by
    rw [one_mul,← cos_pi_div_two_sub (γ*a),← sin_pi_div_two_sub (γ*a)]
    rw [← tan_eq_sin_div_cos,arctan_tan (by linarith [pi_pos]) (by nlinarith)]
    field_simp
  rw [he] at ht
  unfold phaseAngle
  simp only [ite_eq_right h.ne']
  exact ht

theorem phaseAngle_bot (hg : 0 ≤ γ) (ha : 0 < a) (hb : 2*γ*a ≤ π) :
    Tendsto (phaseAngle γ a) atBot (𝓝 (-(1/2 - γ*a/π))) := by
  refine ((phaseAngle_top hg ha hb).comp tendsto_neg_atBot_atTop).neg.congr fun x => ?_
  rw [Function.comp_apply,phaseAngle_odd _ _ _,neg_neg]

theorem phaseDensity_integrable (hg : 0 ≤ γ) (ha : 0 < a) (hb : 2*γ*a ≤ π) :
    Integrable (phaseDensity γ a) := by
  exact even_integrable (phaseDensity_even _ _) <| integrableOn_Ioi_deriv_of_nonneg'
    (fun x _ => phaseAngle_deriv hg ha hb x) (fun x _ => phaseDensity_nonneg hg ha hb x)
    (phaseAngle_top hg ha hb)

theorem phaseDensity_mass (hg : 0 ≤ γ) (ha : 0 < a) (hb : 2*γ*a ≤ π) :
    (∫ x, phaseDensity γ a x) = 1 - 2*γ*a/π := by
  rw [integral_of_hasDerivAt_of_tendsto (phaseAngle_deriv hg ha hb)
    (phaseDensity_integrable hg ha hb) (phaseAngle_bot hg ha hb) (phaseAngle_top hg ha hb)]
  ring

end Quench.Bethe
end
