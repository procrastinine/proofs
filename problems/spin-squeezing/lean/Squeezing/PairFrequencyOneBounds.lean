module

public import Squeezing.PairFrequencyOne

@[expose] public section

/-!
# Integrable bounds for the shift kernels

The natural mesh is uniform in x = (Jt)^γ. A bound by one power
near zero and another at infinity controls the right-endpoint sums,
including the integrable singularity that remains after centering.
-/

noncomputable section
namespace Squeezing.PairNoise.Frequency.One
open Filter MeasureTheory Set

variable {A p q γ x : ℝ} {f E : ℝ → ℝ}

def majorant (A p q x : ℝ) := A * if x ≤ 1 then x^p else x^q

theorem majorant_integrable (A : ℝ) (hp : -1 < p) (hq : q < -1) :
    IntegrableOn (majorant A p q) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
  apply IntegrableOn.union
  · have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' hp)
    exact IntegrableOn.congr_fun (hi.const_mul A) (fun x hx => by simp [majorant,hx.2]) measurableSet_Ioc
  have hi := integrableOn_Ioi_rpow_of_lt hq zero_lt_one
  exact IntegrableOn.congr_fun (hi.const_mul A) (fun x hx => by simp [majorant,not_le.mpr hx]) measurableSet_Ioi

theorem envelope (hA : 0 ≤ A) (hp : -1 < p) (hp' : p ≤ 0) (hq : q < -1)
    (hc : ∀ x : ℝ, 0 < x → ContinuousAt f x)
    (hs : ∀ x : ℝ, 0 < x → |f x| ≤ A*x^p)
    (hl : ∀ x : ℝ, 0 < x → |f x| ≤ A*x^q) : Envelope f (majorant A p q) := by
  refine ⟨hc,?_,majorant_integrable A hp hq⟩
  intro x y hx hy
  rw [Real.norm_eq_abs,majorant]
  split
  · exact (hs y (hx.trans_le hy)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx hy hp') hA)
  exact (hl y (hx.trans_le hy)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx hy (by linarith)) hA)

theorem integrable (h : Envelope f E) : IntegrableOn f (Ioi 0) := by
  have hc : ContinuousOn f (Ioi 0) := fun x hx => (h.continuous x hx).continuousWithinAt
  apply Integrable.mono' h.integrable (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact h.bounded x x hx le_rfl

theorem one_sub_sinc_le (hx : 0 < x) : 1-Real.sinc x ≤ 2*x := by
  rcases lt_or_ge x 1 with h|h
  · have hc := Real.cos_le_sinc (show |x| < Real.pi/2 by
      rw [abs_of_pos hx]; linarith [Real.two_le_pi])
    nlinarith [Real.one_sub_sq_div_two_le_cos (x:=x)]
  linarith [(abs_le.mp (Real.abs_sinc_le_one x)).1]

theorem velocity_pos (γ : ℝ) (hx : 0 < x) : 0 < velocity γ x := by
  have ht := Real.rpow_pos_of_pos hx (1/γ)
  rw [velocity,Real.sinc_of_ne_zero ht.ne']
  exact div_pos (sub_pos.mpr ((div_lt_one ht).mpr (Real.sin_lt ht))) ht

theorem velocity_le (γ : ℝ) (hx : 0 < x) : |velocity γ x| ≤ 2 := by
  have ht := Real.rpow_pos_of_pos hx (1/γ)
  rw [abs_of_pos (velocity_pos _ hx),velocity]
  exact (div_le_iff₀ ht).mpr (one_sub_sinc_le ht)

theorem velocity_continuous (hγ : 0 < γ) (hx : 0 < x) : ContinuousAt (velocity γ) x := by
  have hc := (Real.continuous_rpow_const (by positivity : 0 ≤ 1/γ)).continuousAt (x := x)
  exact (continuousAt_const.sub (Real.continuous_sinc.continuousAt.comp hc)).div hc
    (Real.rpow_pos_of_pos hx _).ne'

theorem velocity_envelope (hγ : 0 < γ) (hu : γ < 1) :
    Envelope (velocity γ) (majorant 2 0 (-1/γ)) := by
  have hq : -1/γ < -1 := by rw [div_lt_iff₀ hγ]; linarith
  apply envelope (by norm_num) (by norm_num) le_rfl hq (fun _ => velocity_continuous hγ)
  · intro x hx
    simpa only [Real.rpow_zero,mul_one] using velocity_le γ hx
  intro x hx
  rw [abs_of_pos (velocity_pos _ hx),velocity,neg_div,Real.rpow_neg hx.le,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp
    (Real.abs_sinc_le_one (x^(1/γ:ℝ)))).1]) (by positivity)

theorem inverse_sq (γ : ℝ) (hx : 0 < x) :
    x^(-2/γ:ℝ) = 1/(x^(1/γ:ℝ))^2 := by
  rw [show -2/γ = -(1/γ*(2:ℕ)) by norm_num; ring,Real.rpow_neg hx.le,
    Real.rpow_mul_natCast hx.le,one_div ((x^(1/γ:ℝ))^2)]

theorem oscillation_envelope (hγ : 1 < γ) (hu : γ < 2) :
    Envelope (oscillation γ) (majorant 1 (-1/γ) (-2/γ)) := by
  have hp := zero_lt_one.trans hγ
  have hs : -1 < -1/γ := by rw [lt_div_iff₀ hp]; linarith
  apply envelope zero_le_one hs (by rw [div_le_iff₀ hp]; linarith) (exponent hp hu)
  · intro x hx
    have hc := (Real.continuous_rpow_const (by positivity : 0 ≤ 1/γ)).continuousAt (x := x)
    exact (Real.continuous_sin.continuousAt.comp hc).div (hc.pow 2) (by positivity)
  · intro x hx
    have ht := Real.rpow_pos_of_pos hx (1/γ)
    rw [oscillation,abs_div,abs_of_nonneg (sq_nonneg (x^(1/γ:ℝ))),one_mul,neg_div,Real.rpow_neg hx.le]
    apply (div_le_div_of_nonneg_right Real.abs_sin_le_abs (sq_nonneg _)).trans
    rw [abs_of_pos ht]
    exact le_of_eq (by field_simp)
  intro x hx
  rw [oscillation,abs_div,abs_of_nonneg (sq_nonneg (x^(1/γ:ℝ))),one_mul,inverse_sq γ hx]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (sq_nonneg _)

theorem residual_envelope : Envelope residual (majorant 3 0 (-2)) := by
  apply envelope (by norm_num) (by norm_num) le_rfl (by norm_num)
  · intro x hx
    exact (velocity_continuous zero_lt_one hx).sub
      (continuousAt_const.div (continuousAt_const.add continuousAt_id) (by positivity))
  · intro x hx
    rw [Real.rpow_zero,mul_one,residual]
    apply (abs_sub _ _).trans
    have hh : |harmonic x| ≤ 1 := by
      rw [harmonic,abs_of_pos (by positivity : 0 < 1/(1+x))]
      exact (div_le_one (by positivity)).mpr (by linarith)
    linarith [velocity_le 1 hx]
  intro x hx
  have hr : residual x = 1/(x*(1+x)) - Real.sin x/x^2 := by
    rw [residual,velocity,harmonic,div_one,Real.rpow_one,Real.sinc_of_ne_zero hx.ne']
    field_simp
    ring
  rw [hr,Real.rpow_neg hx.le,Real.rpow_two,← div_eq_mul_inv]
  apply (abs_sub _ _).trans
  rw [abs_of_pos (by positivity : 0 < 1/(x*(1+x))),abs_div,abs_of_nonneg (sq_nonneg x)]
  apply (add_le_add (one_div_le_one_div_of_le (sq_pos_of_pos hx)
    (by nlinarith : x^2 ≤ x*(1+x))) (div_le_div_of_nonneg_right (Real.abs_sin_le_one _)
      (sq_nonneg x))).trans
  rw [←add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg x)

end Squeezing.PairNoise.Frequency.One
