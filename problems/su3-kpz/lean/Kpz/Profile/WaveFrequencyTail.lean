module

public import Kpz.Profile.WaveFrequencyFubini

/-!
# Quantitative inversion of a two-thirds current mass

A coefficient A in the truncated second moment gives the coefficient
A/2 in the probability tail. The relative error is bounded by five
times the corresponding uniform relative error in the truncated
moments at larger radii.
-/

@[expose] public section
noncomputable section

open Real Filter Set MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile.Frequency

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {R A E D C δ : ℝ}

lemma model_integral (hR : 0 < R) (D : ℝ) :
    IntegrableOn (fun r => 2*r^(-3:ℝ)*(r^(2/3:ℝ)*D)) (Ioi R) ∧
    (∫ r in Ioi R, 2*r^(-3:ℝ)*(r^(2/3:ℝ)*D)) = (3/2)*D*R^(-4/3:ℝ) := by
  have he : (fun r : ℝ => 2*r^(-3:ℝ)*(r^(2/3:ℝ)*D)) =ᵐ[volume.restrict (Ioi R)]
      (fun r => (2*D)*r^(-7/3:ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hp : 0 < r := hR.trans hr
    rw [show (-7/3:ℝ) = -3+2/3 by norm_num,Real.rpow_add hp]
    ring
  refine ⟨((integrableOn_Ioi_rpow_of_lt (show (-7/3:ℝ) < -1 by norm_num)
    hR).const_mul (2*D)).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) hR,
    show (-7/3:ℝ)+1 = -4/3 by norm_num]
  ring

theorem tail_estimate (hR : 0 < R)
    (h : ∀ r, R ≤ r → r^(2/3:ℝ)*(A-E) ≤ second μ r ∧ second μ r ≤ r^(2/3:ℝ)*(A+E)) :
    |tail μ R - (A/2)*R^(-4/3:ℝ)| ≤ (5/2)*E*R^(-4/3:ℝ) := by
  obtain ⟨hi,he⟩ := tail_eq μ hR
  let I := ∫ r in Ioi R, 2*r^(-3:ℝ)*second μ r
  have h₀ : (3/2)*(A-E)*R^(-4/3:ℝ) ≤ I := by
    rw [← (model_integral hR (A-E)).2]
    refine integral_mono_ae (model_integral hR _).1 hi ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hp : 0 < r := hR.trans hr
    exact mul_le_mul_of_nonneg_left (h r hr.le).1 (by positivity)
  have h₁ : I ≤ (3/2)*(A+E)*R^(-4/3:ℝ) := by
    rw [← (model_integral hR (A+E)).2]
    refine integral_mono_ae hi (model_integral hR _).1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hp : 0 < r := hR.trans hr
    exact mul_le_mul_of_nonneg_left (h r hr.le).2 (by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (h R le_rfl).1 (by positivity : 0 ≤ R^(-2:ℝ))
  have h₃ := mul_le_mul_of_nonneg_left (h R le_rfl).2 (by positivity : 0 ≤ R^(-2:ℝ))
  rw [← mul_assoc,← Real.rpow_add hR,show (-2:ℝ)+2/3 = -4/3 by norm_num] at h₂ h₃
  change tail μ R = I - _ at he
  rw [abs_le]
  constructor <;> linarith

theorem tail_power (hC : 0 ≤ C) (hδ : 0 < δ)
    (h : ∀ r : ℝ, 1 < r →
      r^(2/3:ℝ)*(A-C*r^(-δ)) ≤ second μ r ∧ second μ r ≤ r^(2/3:ℝ)*(A+C*r^(-δ)))
    (hR : 1 < R) :
    |R^(4/3:ℝ)*tail μ R - A/2| ≤ (5/2)*C*R^(-δ) := by
  have hp := zero_lt_one.trans hR
  have h₀ := tail_estimate (μ := μ) (A := A) (E := C*R^(-δ)) hp (by
    intro r hr
    have he : C*r^(-δ) ≤ C*R^(-δ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hp hr (neg_nonpos.mpr hδ.le)) hC
    obtain ⟨hl,hu⟩ := h r (hR.trans_le hr)
    have hh : 0 ≤ r^(2/3:ℝ) := Real.rpow_nonneg (hp.le.trans hr) _
    exact ⟨(mul_le_mul_of_nonneg_left (sub_le_sub_left he _) hh).trans hl,
      hu.trans (mul_le_mul_of_nonneg_left (add_le_add_right he _) hh)⟩)
  have h₁ : R^(4/3:ℝ)*R^(-4/3:ℝ) = 1 := by
    rw [← Real.rpow_add hp,show (4/3:ℝ)+(-4/3) = 0 by ring,Real.rpow_zero]
  rw [show R^(4/3:ℝ)*tail μ R - A/2 =
      R^(4/3:ℝ)*(tail μ R - A/2*R^(-4/3:ℝ)) by
      rw [mul_sub,mul_left_comm _ (A/2) _,h₁,mul_one],
    abs_mul,abs_of_pos (by positivity : 0 < R^(4/3:ℝ))]
  refine (mul_le_mul_of_nonneg_left h₀ (by positivity)).trans_eq ?_
  rw [mul_left_comm _ _ (R^(-4/3:ℝ)),h₁,mul_one,mul_assoc]

end Kpz.Profile.Frequency
