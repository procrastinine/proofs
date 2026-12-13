module

public import Quench.Response.Euclidean
public import Quench.Response.Power
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Spatial calibration without a density at zero momentum

The equal-time input is distributional. We test it only at positive separations.
Heat damping allows us to use Fubini before we take the equal-time limit. The
radial formula then identifies the measured function with the diagonal Laplace
transform at every positive separation.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology Complex
open scoped NNReal ENNReal ContDiff

namespace Quench

def momentum (p : Cone) := (p.1 : ℝ) - (p.2 : ℝ)

def softWeight (y : ℝ) := ((1 + |y|)⁻¹)^2

def diagonal (μ : Measure Cone) (r : ℝ) : ℂ := transform μ r r

def SpatialData (μ : Measure Cone) (G : ℝ → ℂ) : Prop :=
  ∀ f, NullTest f → (∫ p, packet f (momentum p) ∂μ) = ∫ X, (f X : ℂ) * G X

variable {μ : Measure Cone} {G : ℝ → ℂ} {f : ℝ → ℝ}

theorem softWeight_pos (y : ℝ) : 0 < softWeight y := by unfold softWeight; positivity

theorem softWeight_continuous : Continuous softWeight := by
  unfold softWeight
  fun_prop (disch := intro; positivity)

theorem momentum_continuous : Continuous momentum := by unfold momentum; fun_prop

theorem momentum_weight (p : Cone) : weight p ≤ softWeight (momentum p) := by
  rw [weight, softWeight, ← mul_inv]
  refine pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) ?_) 2
  have h := abs_sub (p.1 : ℝ) (p.2 : ℝ)
  rw [abs_of_nonneg p.1.coe_nonneg, abs_of_nonneg p.2.coe_nonneg] at h
  unfold momentum
  nlinarith [mul_nonneg p.1.coe_nonneg p.2.coe_nonneg]

theorem weight_of_momentum (hi : Integrable (softWeight ∘ momentum) μ) :
    Integrable weight μ :=
  hi.mono' weight_measurable.aestronglyMeasurable (ae_of_all _ fun p => by
    rw [Real.norm_of_nonneg (weight_pos p).le]; exact momentum_weight p)

theorem packet_momentum_integrable (hi : Integrable (softWeight ∘ momentum) μ)
    (hf : NullTest f) : Integrable (fun p => packet f (momentum p)) μ := by
  obtain ⟨C, hC⟩ := hf.packet_decay
  exact (hi.const_mul C).mono' (hf.packet_continuous.comp momentum_continuous).aestronglyMeasurable
    (ae_of_all _ fun p => hC _)

theorem diagonal_continuous (hμ : Integrable weight μ) :
    ContinuousOn (diagonal μ) (Ioi 0) := by
  intro r hr
  have hh : 0 < (r : ℂ).re := hr
  exact ((transform_analytic hμ (s := id) (t := id) analyticAt_id analyticAt_id hh hh).continuousAt.comp
    (f := Complex.ofReal) continuous_ofReal.continuousAt).continuousWithinAt

theorem diagonal_antitone (hμ : Integrable weight μ) {r s : ℝ} (hr : 0 < r) (hs : r ≤ s) :
    ‖diagonal μ s‖ ≤ ‖diagonal μ r‖ := by
  simp only [diagonal, transform_real, norm_real, laplace]
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => (heat_pos _ _ _).le)),
    Real.norm_of_nonneg (integral_nonneg (fun _ => (heat_pos _ _ _).le))]
  have h := hr.trans_le hs
  refine integral_mono (heat_integrable hμ h h) (heat_integrable hμ hr hr) (fun p => ?_)
  unfold heat
  gcongr

theorem NullTest.mul_integrable (hf : NullTest f) (hc : ContinuousOn G (Ioi 0)) :
    Integrable (fun t => (f t : ℂ) * G t) volume := by
  have hi : IntegrableOn (fun t => (f t : ℂ) * G t) (tsupport f) volume :=
    ContinuousOn.integrableOn_compact hf.compact.isCompact
      ((continuous_ofReal.comp hf.smooth.continuous).continuousOn.mul (hc.mono hf.positive))
  apply Integrable.congr ((integrable_indicator_iff (isClosed_tsupport _).measurableSet).mpr hi)
  refine ae_of_all _ fun t => ?_
  by_cases ht : t ∈ tsupport f
  · exact indicator_of_mem ht _
  · simp [indicator_of_notMem ht, image_eq_zero_of_notMem_tsupport ht]

theorem complexHeat_spatial (p : Cone) (X τ : ℝ) :
    complexHeat ((-(τ : ℂ) * I - X) * I) ((-(τ : ℂ) * I + X) * I) p =
      wave (momentum p) X * ↑(heat τ τ p) := by
  simp only [complexHeat, heat, wave, momentum, ofReal_mul, ofReal_neg, ofReal_sub, ofReal_exp,
    ← Complex.exp_add]
  congr 1
  ring_nf
  simp only [I_sq]
  ring

theorem packet_damped (hμ : Integrable weight μ) (hf : NullTest f)
    {τ : ℝ} (hτ : 0 < τ) :
    (∫ p, packet f (momentum p) * (heat τ τ p : ℂ) ∂μ) =
      ∫ X : ℝ, (f X : ℂ) * correlation μ X (-(τ : ℂ) * I) := by
  have : SFinite μ := spectral_sFinite hμ
  let F := fun p X => wave (momentum p) X * (f X : ℂ) * (heat τ τ p : ℂ)
  have hm : Measurable (Function.uncurry F) := by
    unfold Function.uncurry F heat wave momentum
    have hc := hf.smooth.continuous
    fun_prop
  have hi : Integrable (Function.uncurry F) (μ.prod volume) := by
    have hj := (hf.smooth.continuous.integrable_of_hasCompactSupport (μ := volume) hf.compact).norm
    refine ((heat_integrable hμ hτ hτ).mul_prod hj).mono' hm.aestronglyMeasurable ?_
    exact ae_of_all _ fun p => by
      simp only [Function.uncurry, F, norm_mul, norm_wave, one_mul, norm_real,
        Real.norm_of_nonneg (heat_pos _ _ _).le]
      exact (mul_comm _ _).le
  calc
    _ = ∫ p, ∫ X, F p X ∂volume ∂μ := by simp only [F, integral_mul_const, packet]
    _ = ∫ X, ∫ p, F p X ∂μ := integral_integral_swap hi
    _ = _ := by
      simp only [correlation, transform, complexHeat_spatial, F,
        mul_comm (wave _ _) (↑(f _) : ℂ), mul_assoc, integral_const_mul]

theorem heat_le_one {r : ℝ} (hr : 0 ≤ r) (p : Cone) : heat r r p ≤ 1 := by
  unfold heat
  rw [← Real.exp_add, Real.exp_le_one_iff]
  exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) p.1.coe_nonneg)
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) p.2.coe_nonneg)

theorem packet_damped_limit (hi : Integrable (softWeight ∘ momentum) μ) (hf : NullTest f) :
    Tendsto (fun τ => ∫ p, packet f (momentum p) * (heat τ τ p : ℂ) ∂μ)
      (𝓝[>] 0) (𝓝 (∫ p, packet f (momentum p) ∂μ)) := by
  have hj := packet_momentum_integrable hi hf
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hj.norm ?_
  · exact .of_forall fun τ => hj.aestronglyMeasurable.mul
      (continuous_ofReal.measurable.comp (heat_measurable τ τ)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    refine ae_of_all _ fun p => ?_
    rw [norm_mul, Complex.norm_of_nonneg (heat_pos _ _ _).le]
    exact mul_le_of_le_one_right (norm_nonneg _) (heat_le_one (le_of_lt hτ) p)
  · refine ae_of_all _ fun p => ?_
    have hc : Continuous (fun τ => packet f (momentum p) * (heat τ τ p : ℂ)) := by
      unfold heat
      fun_prop
    simpa [heat] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

theorem diagonal_damped_limit (hμ : Integrable weight μ) (hf : NullTest f) :
    Tendsto (fun τ : ℝ => ∫ X, (f X : ℂ) * diagonal μ (Real.sqrt (X^2+τ^2)))
      (𝓝[>] 0) (𝓝 (∫ X, (f X : ℂ) * diagonal μ X)) := by
  have hd := diagonal_continuous hμ
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    (hf.mul_integrable hd).norm ?_
  · refine .of_forall fun τ => (hf.mul_integrable ?_).aestronglyMeasurable
    exact hd.comp (by fun_prop) (fun X hX => Real.sqrt_pos_of_pos
      (by have hp : 0 < X := hX; positivity))
  · refine .of_forall fun τ => ae_of_all _ fun X => ?_
    by_cases h : f X = 0
    · simp [h]
    have hX : 0 < X := hf.positive (subset_closure h)
    rw [norm_mul, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply diagonal_antitone hμ hX
    exact (Real.le_sqrt hX.le (by positivity)).mpr (by nlinarith [sq_nonneg τ])
  · refine ae_of_all _ fun X => ?_
    by_cases h : f X = 0
    · simp [h]
    have hX : 0 < X := hf.positive (subset_closure h)
    have hc : Continuous (fun τ : ℝ => Real.sqrt (X^2+τ^2)) := by fun_prop
    have he := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [show Real.sqrt (X^2+(0:ℝ)^2) = X by simp [Real.sqrt_sq hX.le]] at he
    exact (((hd.continuousAt (Ioi_mem_nhds hX)).tendsto.comp he).const_mul (f X : ℂ))

/-- The spatial distribution is represented on the open half-line by the radial
Laplace function. This avoids any assumption on a density at zero momentum. -/
theorem Spacelike.spatialData (hs : Spacelike μ) (hi : Integrable (softWeight ∘ momentum) μ) :
    SpatialData μ (diagonal μ) := by
  intro f hf
  have hμ := weight_of_momentum hi
  refine tendsto_nhds_unique_of_eventuallyEq (packet_damped_limit hi hf)
    (diagonal_damped_limit hμ hf) ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  rw [packet_damped hμ hf hτ]
  simp only [(hs.front hμ).euclidean hμ _ (show 0 < τ from hτ), diagonal, transform_real]

theorem SpatialData.unique {H : ℝ → ℂ} (hG : SpatialData μ G) (hH : SpatialData μ H)
    (hc : ContinuousOn G (Ioi 0)) (hd : ContinuousOn H (Ioi 0)) : EqOn G H (Ioi 0) := by
  have ha : ∀ᵐ t : ℝ, t ∈ Ioi (0:ℝ) → (G-H) t = 0 := by
    apply isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hc.sub hd).locallyIntegrableOn measurableSet_Ioi)
    intro f hs hcc hp
    have hf : NullTest f := ⟨hs,hcc,hp⟩
    simp only [real_smul, Pi.sub_apply, mul_sub]
    rw [integral_sub (hf.mul_integrable hc) (hf.mul_integrable hd),
      ← hG _ hf, ← hH _ hf, sub_self]
  refine Measure.eqOn_of_ae_eq (μ := volume) ?_ hc hd (by rw [isOpen_Ioi.interior_eq]; exact subset_closure)
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae ha] with t ht h
  exact sub_eq_zero.mp (h ht)

theorem spatial_law (hs : Spacelike μ) (hi : Integrable (softWeight ∘ momentum) μ)
    (hG : SpatialData μ G) (hc : ContinuousOn G (Ioi 0)) {r : ℝ} (hr : 0 < r) :
    (laplace μ r r : ℂ) = G r := by
  rw [← transform_real]
  exact (hs.spatialData hi).unique hG (diagonal_continuous (weight_of_momentum hi)) hc hr

theorem spatial_power_spectrum (hs : Spacelike μ) (hi : Integrable (softWeight ∘ momentum) μ)
    {x A : ℝ} (hx : 0 < x) (hx' : x < 2) (hA : 0 ≤ A)
    (hG : SpatialData μ (fun r => ↑(A * r ^ (-2*x)))) :
    μ = ENNReal.ofReal A • powerSpectrum x := by
  have hμ := weight_of_momentum hi
  apply power_law_spectrum hμ (hs.front hμ) hx hx' one_pos one_pos one_pos hA
  intro k
  rw [(hs.front hμ).autocorrelation_eq hμ one_pos]
  have hc : ContinuousOn (fun r : ℝ => (↑(A * r ^ (-2*x)) : ℂ)) (Ioi 0) := by
    intro r hr
    have hp : 0 < r := hr
    exact (continuous_ofReal.continuousAt.comp (continuousAt_const.mul
      (continuousAt_id.rpow_const (Or.inl hp.ne')))).continuousWithinAt
  exact ofReal_injective (spatial_law hs hi hG hc (by positivity))

end Quench
end
