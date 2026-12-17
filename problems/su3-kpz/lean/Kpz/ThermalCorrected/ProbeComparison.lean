import Kpz.ThermalCorrected.ProbeTail
import Kpz.ThermalCorrected.ProbePair
import Kpz.ThermalCurrent.Weak

/-!
# Comparing thermal waves by their real-time correlations

Two Hilbert spaces may have different dynamics and different boundary
interactions. For time integrals only their real autocorrelations
through the observation time need to be close.
-/

noncomputable section
open MeasureTheory Filter Set Kpz.ThermalCurrent
open scoped Topology InnerProductSpace ENNReal

namespace Kpz.ThermalTransport

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : ℝ → H →L[ℂ] H} {P : Set ℝ → H →L[ℂ] H}

namespace timeSum

/-- The autocorrelation error is measured in units of the inverse
square observation time. -/
def Close {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (T D : ℝ)
    (V : ℝ → H →L[ℂ] H) (x : H) (W : ℝ → K →L[ℂ] K) (z : K) : Prop :=
  ∀ u : ℝ, |u| ≤ T → |(⟪x,V u x⟫_ℂ).re - (⟪z,W u z⟫_ℂ).re| ≤ (D/T)^2

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {W : ℝ → K →L[ℂ] K} {x : H} {z : K} {T D : ℝ}

omit [CompleteSpace H] [CompleteSpace K] in
theorem Close.symm (h : Close T D V x W z) : Close T D W z V x :=
  fun u hu => by rw [abs_sub_comm]; exact h u hu

private lemma square_bound {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ u : ℝ, |u| ≤ T → |f u - g u| ≤ (D/T)^2)
    {t : ℝ} (ht : 0 ≤ t) (h : t ≤ T) :
    |squareIntegral f t - squareIntegral g t| ≤ (t*(D/T))^2 := by
  have hi (p : ℝ → ℝ) (hp : Continuous p) : Continuous fun u => ∫ v in (0:ℝ)..t, p (u-v) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun u v => p (u-v)) (hp.comp (continuous_fst.sub continuous_snd)) _ _
  unfold squareIntegral
  rw [← intervalIntegral.integral_sub ((hi f hf).intervalIntegrable _ _)
    ((hi g hg).intervalIntegrable _ _),← Real.norm_eq_abs]
  have hs (u : ℝ) (hu : u ∈ uIoc (0:ℝ) t) :
      ‖(∫ v in (0:ℝ)..t, f (u-v)) - ∫ v in (0:ℝ)..t, g (u-v)‖ ≤ (D/T)^2*t := by
    have hu₁ : Continuous (fun v => f (u-v)) := by fun_prop
    have hu₂ : Continuous (fun v => g (u-v)) := by fun_prop
    rw [← intervalIntegral.integral_sub (hu₁.intervalIntegrable _ _) (hu₂.intervalIntegrable _ _)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (D/T)^2) ?_).trans_eq
      (by rw [sub_zero,abs_of_nonneg ht])
    intro v hv
    rw [uIoc_of_le ht] at hu hv
    rw [Real.norm_eq_abs]
    exact he (u-v) (abs_le.mpr ⟨by linarith [hu.1,hv.2],by linarith [hu.2,hv.1]⟩)
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hs).trans_eq
    (by rw [sub_zero,abs_of_nonneg ht]; ring)

theorem Close.bound (h : Close T D V x W z) (hv : Inputs.UGroup V) (hw : Inputs.UGroup W)
    (hD : 0 ≤ D) {t : ℝ} (ht : 0 ≤ t) (htt : t ≤ T) :
    ‖timeSum V t x‖ ≤ ‖timeSum W t z‖ + t*(D/T) := by
  have hT := ht.trans htt
  have he : |‖timeSum V t x‖^2 - ‖timeSum W t z‖^2| ≤ (t*(D/T))^2 := by
    rw [timeSum,timeSum,integrated_kernel hv,integrated_kernel hw]
    exact square_bound (Complex.continuous_re.comp (continuous_const.inner (hv.cont x)))
      (Complex.continuous_re.comp (continuous_const.inner (hw.cont z))) h ht htt
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [(abs_le.mp he).2,show 0 ≤ ‖timeSum W t z‖ * (t*(D/T)) by positivity]

theorem Close.growth (h : Close T D V x W z) (hv : Inputs.UGroup V) (hw : Inputs.UGroup W)
    (hD : 0 ≤ D) (hT : 1 ≤ T) {M a : ℝ} (h₀ : 0 ≤ a) (ha : a ≤ 1)
    (hM : ∀ t : ℝ, 0 < t → ‖timeSum W t z‖ ≤ M*t^(1-a))
    (t : ℝ) (ht : 0 < t) (htt : t ≤ T) :
    ‖timeSum V t x‖ ≤ (M+D)*t^(1-a) := by
  have hT₀ := zero_lt_one.trans_le hT
  have he : t^a ≤ T := by
    apply le_trans (Real.rpow_le_rpow ht.le htt h₀)
    simpa using Real.rpow_le_rpow_of_exponent_le hT ha
  rw [add_mul]
  refine (h.bound hv hw hD ht.le htt).trans (add_le_add (hM _ ht) ?_)
  rw [Real.rpow_sub ht,Real.rpow_one,mul_div_assoc',mul_div_assoc',div_le_div_iff₀ hT₀
    (by positivity),mul_comm t D]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end timeSum

end Kpz.ThermalTransport
