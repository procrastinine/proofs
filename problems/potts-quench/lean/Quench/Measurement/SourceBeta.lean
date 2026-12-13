module

public import Quench.Measurement.SourceClock

/-!
# Complementary powers in the Abel inversion
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Real
namespace Quench.Thermal.Source

variable {x r a b t y u v : ℝ}

/-- Euler's integral in real notation. -/
theorem beta_value (ha : 0 < a) (hb : 0 < b) :
    (∫ t in (0:ℝ)..1, t^(a-1) * (1-t)^(b-1)) = Gamma a * Gamma b / Gamma (a+b) := by
  have h : Complex.betaIntegral (↑a) (↑b) = (↑(Gamma a * Gamma b / Gamma (a+b)):ℂ) := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ ha hb,← Complex.ofReal_add,
      Complex.Gamma_ofReal,Complex.Gamma_ofReal,Complex.Gamma_ofReal,
      Complex.ofReal_div,Complex.ofReal_mul]
  apply Complex.ofReal_injective
  rw [← h,Complex.betaIntegral,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo,← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  rw [Complex.ofReal_mul,Complex.ofReal_cpow ht.1.le,Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le)]
  push_cast
  rfl

theorem beta_positive (ha : 0 < a) (hb : 0 < b) : 0 < Gamma a * Gamma b / Gamma (a+b) :=
  div_pos (mul_pos (Gamma_pos_of_pos ha) (Gamma_pos_of_pos hb)) (Gamma_pos_of_pos (add_pos ha hb))

def pair (x y v t : ℝ) := (t-y)^(-x) * (v-t)^x

theorem complementary (hx : 0 < x) (hx' : x < 1) :
    (∫ t in (0:ℝ)..1, t^(-x) * (1-t)^x) = π*x/sin (π*x) := by
  have h := beta_value (sub_pos.mpr hx') (show 0 < x+1 by positivity)
  rw [show 1-x-1 = -x by ring,add_sub_cancel_right,show 1-x+(x+1) = 2 by ring,
    Gamma_two,div_one,Gamma_add_one hx.ne',mul_comm (Gamma _),mul_assoc,
    Gamma_mul_Gamma_one_sub] at h
  exact h.trans (by ring)

theorem pair_affine (x : ℝ) (h : y < v) (ht : t ∈ Ioo (0:ℝ) 1) :
    pair x y v (y+(v-y)*t) = t^(-x) * (1-t)^x := by
  have hp := sub_pos.mpr h
  have h₁ := ht.1
  have h₂ := sub_pos.mpr ht.2
  rw [pair,add_sub_cancel_left,show v-(y+(v-y)*t)=(v-y)*(1-t) by ring,
    mul_rpow hp.le h₁.le,mul_rpow hp.le h₂.le,rpow_neg hp.le]
  have h₃ := rpow_pos_of_pos hp x
  field_simp

theorem pair_value (hx : 0 < x) (hx' : x < 1) (h : y < v) :
    (∫ t in y..v, pair x y v t) = (v-y)*(π*x/sin (π*x)) := by
  have hi := intervalIntegral.integral_comp_add_mul (a := 0) (b := 1)
    (pair x y v) (sub_pos.mpr h).ne' y
  rw [mul_zero,add_zero,mul_one,add_sub_cancel,smul_eq_mul] at hi
  apply mul_left_cancel₀ (inv_ne_zero (sub_pos.mpr h).ne')
  rw [inv_mul_cancel_left₀ (sub_pos.mpr h).ne',← hi,← complementary hx hx',
    intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht => pair_affine x h ht

theorem pair_integrable (hx : 0 < x) (hx' : x < 1) (h : y < v) :
    IntervalIntegrable (pair x y v) volume y v := by
  have hs := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hx)
    (by nlinarith [pi_pos] : π*x < π)
  have hp : 0 < ∫ t in y..v, pair x y v t := by
    rw [pair_value hx hx' h]
    exact mul_pos (sub_pos.mpr h) (by positivity)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h.le]
  by_contra hh
  rw [intervalIntegral.integral_of_le h.le,integral_Ioc_eq_integral_Ioo,integral_undef hh] at hp
  exact lt_irrefl _ hp

end Quench.Thermal.Source
end
