import Kpz.Transport.ScalarMeasures

/-! # Absolute moments of the bands and of the scalar charge -/

noncomputable section
open MeasureTheory Set Filter Topology intervalIntegral
open scoped ENNReal Interval
namespace Kpz.Transport.Scalar

def moment (p : ℝ) (μ : Measure ℝ) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (|x| ^ p) ∂μ

lemma moment_zero (μ : Measure ℝ) : moment 0 μ = μ univ := by simp [moment]

lemma moment_add (p : ℝ) (μ ν : Measure ℝ) : moment p (μ + ν) = moment p μ + moment p ν :=
  lintegral_add_measure _ _ _

lemma moment_smul (p : ℝ) (c : ℝ≥0∞) (μ : Measure ℝ) :
    moment p (c • μ) = c * moment p μ := lintegral_smul_measure _ _

lemma moment_symm (p : ℝ) (μ : Measure ℝ) : moment p (symm μ) = 2 * moment p μ := by
  rw [symm, moment_add]
  unfold moment
  rw [lintegral_map (by fun_prop) (by fun_prop)]
  simp [abs_neg, two_mul]

lemma moment_dirac (p x : ℝ) : moment p (Measure.dirac x) = ENNReal.ofReal (|x| ^ p) := by
  simp [moment]

lemma moment_band (p q a b : ℝ) (ha : 0 ≤ a) :
    moment p (band q a b) = band (p + q) a b univ := by
  rw [moment, band, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    band, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hx' := lt_of_le_of_lt ha hx.1
  simp only [Pi.mul_apply]
  rw [abs_of_pos hx', Real.rpow_add hx', mul_comm (x ^ p), ENNReal.ofReal_mul (Real.rpow_nonneg hx'.le _)]

lemma current_moment (p D ε L a β : ℝ) (he : 0 ≤ ε * L) (hD : 0 ≤ D) :
    moment p (current D ε L a β) = 2 * (
      ENNReal.ofReal (β / 2) * ENNReal.ofReal (|ε / L| ^ p) +
      ENNReal.ofReal (128 * L ^ 3 * D) * ENNReal.ofReal (|16 * ε * L ^ 3| ^ p) +
      ENNReal.ofReal a * band (p + -(1/3 : ℝ)) (ε * L) D univ +
      ENNReal.ofReal (2/3) * band (p + -(1/3 : ℝ)) D 1 univ) := by
  simp only [current, moment_symm, positiveCurrent, moment_add, moment_smul, moment_dirac,
    moment_band p _ _ _ he, moment_band p _ _ _ hD]

lemma charge_univ (D : ℝ) (I : Measure ℝ) :
    charge D I univ = ENNReal.ofReal (D^2) * moment (-2) I := by
  rw [charge, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, moment,
    ← lintegral_const_mul _ (by fun_prop)]
  apply lintegral_congr
  intro ω
  rw [← ENNReal.ofReal_mul (sq_nonneg D)]
  congr 1
  rw [Real.rpow_neg (abs_nonneg _)]
  norm_num [sq_abs, div_eq_mul_inv]

end Kpz.Transport.Scalar
