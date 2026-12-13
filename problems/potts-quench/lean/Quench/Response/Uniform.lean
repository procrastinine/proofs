module

public import Quench.Response.Detector
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Loss in a uniform field

At positive time the integrated response is supported on a finite interval in space.
Integrating first across this interval gives a beta integral. Euler's reflection
identity then relates the result to the normalization of the spectral density.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology
open scoped NNReal ENNReal

namespace Quench

def spectralAmplitude (x : ℝ) : ℝ := Real.pi * 4 ^ (1-x) / Real.Gamma x ^ 2

def lossAmplitude (x : ℝ) : ℝ :=
  Real.pi * spectralAmplitude x / (Real.Gamma (3-2*x) * Real.sin (Real.pi*x))

variable {x T R s : ℝ}

theorem scaled_beta (hx' : x < 1) {r : ℝ} (hr : 0 < r) :
    ∫ y in Ioo 0 r, y ^ (-x) * (r-y) ^ (-x) =
      r ^ (1-2*x) * (Real.Gamma (1-x) ^ 2 / Real.Gamma (2-2*x)) := by
  have h : 0 < (↑(1-x) : ℂ).re := sub_pos.mpr hx'
  have hb := Complex.betaIntegral_scaled (↑(1-x)) (↑(1-x)) hr
  rw [intervalIntegral.integral_of_le hr.le, integral_Ioc_eq_integral_Ioo,
    Complex.betaIntegral_eq_Gamma_mul_div _ _ h h, ← Complex.ofReal_add,
    show 1-x+(1-x) = 2-2*x by ring, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    show (↑(2-2*x) : ℂ) - 1 = ↑(1-2*x) by push_cast; ring] at hb
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_cpow hr.le,
    sq, ← hb, ← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y hy
  dsimp only
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hy.1.le,
    Complex.ofReal_cpow (sub_nonneg.mpr hy.2.le), Complex.ofReal_sub,
    show (↑(1-x) : ℂ) - 1 = ↑(-x) by push_cast; ring]

theorem integral_front (hx' : x < 1) (hT : 0 < T) :
    ∫ X in Ioo (-T) T, (T ^ 2 - X ^ 2) ^ (-x) =
      (2*T) ^ (1-2*x) * (Real.Gamma (1-x) ^ 2 / Real.Gamma (2-2*x)) := by
  have h := intervalIntegral.integral_comp_sub_right (a := 0) (b := 2*T)
    (fun X : ℝ => (T ^ 2 - X ^ 2) ^ (-x)) T
  rw [zero_sub, show 2*T-T = T by ring] at h
  rw [← scaled_beta hx' (by positivity), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : -T ≤ T), ← h]
  rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y hy
  dsimp only
  rw [show T ^ 2 - (y-T) ^ 2 = y*(2*T-y) by ring,
    Real.mul_rpow hy.1.le (sub_nonneg.mpr hy.2.le)]

theorem commutator_spatial_integral (hx' : x < 1) (hT : 0 < T) (hR : T ≤ R) :
    ∫ X in Ioo (-R) R, commutator x X T =
      2 * Real.sin (Real.pi*x) * ((2*T) ^ (1-2*x) *
        (Real.Gamma (1-x) ^ 2 / Real.Gamma (2-2*x))) := by
  have h0 (X : ℝ) (hX : X ∉ Ioo (-T) T) : commutator x X T = 0 := by
    rw [commutator, abs_of_pos hT, ite_eq_right (fun h => hX (abs_lt.mp h))]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun X hX => h0 X (fun h => hX (Ioo_subset_Ioo (neg_le_neg hR) hR h))),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero h0, ← integral_front hx' hT,
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro X hX
  dsimp only
  rw [commutator, abs_of_pos hT, ite_eq_left (abs_lt.mpr hX), ite_eq_left hT, one_mul]

theorem lossAmplitude_pos (hx : 0 < x) (hx' : x < 1) : 0 < lossAmplitude x := by
  have hp := Real.pi_pos
  have hs := Real.sin_pos_of_pos_of_lt_pi (mul_pos hp hx) (by nlinarith : Real.pi*x < Real.pi)
  have hg := Real.Gamma_pos_of_pos hx
  have hk := Real.Gamma_pos_of_pos (by linarith : 0 < 3-2*x)
  unfold lossAmplitude spectralAmplitude
  positivity

theorem lossAmplitude_eq (hx : 0 < x) (hx' : x < 1) :
    lossAmplitude x = 2 * Real.sin (Real.pi*x) * (2 ^ (1-2*x) *
      (Real.Gamma (1-x) ^ 2 / Real.Gamma (2-2*x))) / (2-2*x) := by
  have hp := Real.pi_pos
  have hs := Real.sin_pos_of_pos_of_lt_pi (mul_pos hp hx) (by nlinarith : Real.pi*x < Real.pi)
  have h1 := Real.Gamma_pos_of_pos hx
  have h2 : 0 < 2-2*x := by linarith
  have h3 := Real.Gamma_pos_of_pos h2
  have h4 : (4 : ℝ) ^ (1-x) = 2 * 2 ^ (1-2*x) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num [Real.rpow_two],
      ← Real.rpow_mul (by norm_num), show 2*(1-x) = 1+(1-2*x) by ring,
      Real.rpow_add (by norm_num), Real.rpow_one]
  have hg : Real.Gamma (1-x) = Real.pi / Real.sin (Real.pi*x) / Real.Gamma x := by
    rw [eq_div_iff h1.ne', mul_comm, Real.Gamma_mul_Gamma_one_sub]
  unfold lossAmplitude spectralAmplitude
  rw [h4, hg, show 3-2*x = 2-2*x+1 by ring, Real.Gamma_add_one h2.ne']
  field_simp

theorem uniform_integral (hx : 0 < x) (hx' : x < 1) (hs : 0 ≤ s) (hR : s ≤ R) :
    ∫ T in Ioo 0 s, ∫ X in Ioo (-R) R, commutator x X T =
      lossAmplitude x * s ^ (2-2*x) := by
  let C := 2 * Real.sin (Real.pi*x) * (2 ^ (1-2*x) *
    (Real.Gamma (1-x) ^ 2 / Real.Gamma (2-2*x)))
  calc
    _ = ∫ T in Ioo 0 s, C * T ^ (1-2*x) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro T hT
      dsimp only [C]
      rw [commutator_spatial_integral hx' hT.1 (hT.2.le.trans hR),
        Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hT.1.le]
      ring
    _ = _ := by
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hs, integral_rpow (Or.inl (by linarith)),
        show 1-2*x+1 = 2-2*x by ring, Real.zero_rpow (by linarith : 2-2*x ≠ 0), sub_zero,
        lossAmplitude_eq hx hx']
      unfold C
      ring

end Quench
end
