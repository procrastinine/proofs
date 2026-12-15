import Kpz.Profile.WaveFrequencyFinitePartRemainder
import Kpz.Profile.WaveQuarticDifferentiation

/-!
# The frequency remainder after two powers

A quartic response term becomes a frequency term of order `8/3`.
For the remainder we need a bound at every frequency because the
Fourier variable of a test can be arbitrarily large.
-/

noncomputable section

open MeasureTheory Real Filter Asymptotics SchwartzMap
open scoped Topology

namespace Kpz.Profile.Quartic

open Frequency.FinitePart

variable {μ : Measure ℝ} {F : ℝ → ℝ} {A B c : ℝ}

def residual (μ : Measure ℝ) (A B t : ℝ) :=
  defect μ A t + B * |t|^(8/3:ℝ)

theorem residual_power
    (hμ : ∀ t : ℝ, charFun μ t = (F (|t|^(2/3:ℝ)) : ℂ))
    (hF : (fun k => F k - (1 - A*k^2 + B*k^4)) =O[𝓝 0] (fun k => |k|^(4+c))) :
    residual μ A B =O[𝓝 0] (fun t => |t|^(8/3+2*c/3)) := by
  have hp : Tendsto (fun t : ℝ => |t|^(2/3:ℝ)) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => |t|^(2/3:ℝ)) := by fun_prop
    simpa only [abs_zero,Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)] using h.tendsto 0
  obtain ⟨C,h⟩ := isBigO_iff.mp hF
  refine isBigO_iff.mpr ⟨C,?_⟩
  filter_upwards [hp.eventually h] with t ht
  rw [← Real.rpow_mul_natCast (abs_nonneg _) _ 2,← Real.rpow_mul_natCast (abs_nonneg _) _ 4,
    show (2/3:ℝ)*(2:ℕ) = 4/3 by norm_num,show (2/3:ℝ)*(4:ℕ) = 8/3 by norm_num,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) (2/3:ℝ)),
    ← Real.rpow_mul (abs_nonneg _),show (2/3:ℝ)*(4+c) = 8/3+2*c/3 by ring] at ht
  apply le_trans _ ht
  rw [residual,defect,hμ,Complex.ofReal_re]
  apply le_of_eq
  rw [← norm_neg]
  congr 1
  ring

variable [IsProbabilityMeasure μ]

theorem residual_bound (hc : 0 ≤ c)
    (h : residual μ A B =O[𝓝 0] (fun t => |t|^(8/3+2*c/3))) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |residual μ A B t| ≤ C * |t|^(8/3+2*c/3) := by
  let q := 8/3+2*c/3
  have hq : 8/3 ≤ q := by unfold q; linarith
  obtain ⟨C,hC,hh⟩ := h.exists_pos
  have hd : defect μ A =O[𝓝 0] (fun t => |t|^(8/3:ℝ)) := by
    refine isBigO_iff.mpr ⟨C + |B|,?_⟩
    filter_upwards [hh.bound,Metric.ball_mem_nhds (0:ℝ) zero_lt_one] with t ht hv
    have hu : |t| ≤ 1 := by simpa only [Real.dist_eq,sub_zero] using (Metric.mem_ball.mp hv).le
    have he := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg t) hu
      (by norm_num : (0:ℝ) ≤ 8/3) hq
    rw [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity)] at ht ⊢
    have hs : |defect μ A t| ≤ |residual μ A B t| + |B| * |t|^(8/3:ℝ) := by
      have hv' := abs_sub (residual μ A B t) (B * |t|^(8/3:ℝ))
      rw [residual,add_sub_cancel_right,abs_mul,abs_of_nonneg
        (Real.rpow_nonneg (abs_nonneg t) _)] at hv'
      exact hv'
    apply hs.trans
    rw [add_mul]
    exact add_le_add (ht.trans (mul_le_mul_of_nonneg_left he hC.le)) le_rfl
  obtain ⟨K,hK,hout⟩ := defect_bound (by norm_num : (2:ℝ) ≤ 8/3) hd
  obtain ⟨δ,hδ,hin⟩ := Metric.eventually_nhds_iff.mp hh.bound
  refine ⟨max C ((K + |B|) * δ^(8/3-q)),lt_max_of_lt_left hC,fun t => ?_⟩
  rcases lt_or_ge |t| δ with ht|ht
  · have hv := hin (y := t) (by simpa only [Real.dist_eq,sub_zero] using ht)
    rw [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity)] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have he : |t|^(8/3:ℝ) ≤ δ^(8/3-q) * |t|^q := by
      have ht₀ := hδ.trans_le ht
      apply le_trans _ (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hδ ht (sub_nonpos.mpr hq)) (by positivity))
      rw [← Real.rpow_add ht₀,sub_add_cancel]
    unfold residual
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _),mul_assoc (K + |B|)]
    apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ K + |B|))
    rw [add_mul]
    exact add_le_add (hout t) le_rfl

/-- The coefficient multiplying the second singular integral. -/
def nextCoefficient (B : ℝ) := √3 * Gamma (11/3) / (2*π) * B

theorem nextCoefficient_mul (B : ℝ) :
    nextCoefficient B * (2*π / (√3 * Gamma (11/3))) = B := by
  have h := Gamma_pos_of_pos (by norm_num : (0:ℝ) < 11/3)
  unfold nextCoefficient
  field_simp

end Kpz.Profile.Quartic
