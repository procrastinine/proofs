module

public import Kpz.Profile.WaveSquareEnvelopeAlgebra
public import Kpz.Profile.WaveSquareAnalyticSample
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Analytic dependence in mean square

A square-integrable majorant for the samples on a disk bounds every
difference quotient from its centre. Dominated convergence then gives
the complex derivative in the space of square-integrable variables.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Metric Set
open scoped Topology InnerProductSpace

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℂ → Ω → ℂ} {c : ℂ}

lemma l2_squared (v : Lp ℂ 2 μ) {g : Ω → ℂ} (he : ∀ᵐ ω ∂μ, v ω = g ω) :
    ‖v‖^2 = ∫ ω, ‖g ω‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he] with ω hω
  rw [hω,real_inner_self_eq_norm_sq]

lemma Dominated.l2 (h : Dominated μ (ball c 2) f) (hm : AEStronglyMeasurable (f c) μ) :
    MemLp (f c) 2 μ := by
  obtain ⟨M,hM,hb⟩ := h 1
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  refine hM.mono' (hm.norm.pow 2) ?_
  filter_upwards [hb] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hω _ (mem_ball_self zero_lt_two)

private lemma disk_slope {g : ℂ → ℂ} {M : ℝ}
    (hd : DifferentiableOn ℂ g (ball c 2))
    (hg : ∀ z ∈ ball c 2, ‖g z‖^2 ≤ M) {z : ℂ} (hz : z ∈ ball c 2) :
    ‖dslope g c z‖^2 ≤ M := by
  have hb : MapsTo g (ball c 2) (closedBall (g c) (2*Real.sqrt M)) := by
    intro t ht
    rw [mem_closedBall,dist_eq_norm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (Real.le_sqrt_of_sq_le (hg _ ht))
      (Real.le_sqrt_of_sq_le (hg _ (mem_ball_self zero_lt_two))))
  have hm := (sq_nonneg _).trans (hg c (mem_ball_self zero_lt_two))
  have hs := Complex.norm_dslope_le_div_of_mapsTo_ball hd hb hz
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hs
  exact (pow_le_pow_left₀ (norm_nonneg _) hs 2).trans_eq (Real.sq_sqrt hm)

lemma Dominated.l2_derivative [IsFiniteMeasure μ] (h : Dominated μ (ball c 2) f)
    (hd : ∀ᵐ ω ∂μ, DifferentiableOn ℂ (fun z => f z ω) (ball c 2))
    (hm : ∀ z, AEStronglyMeasurable (f z) μ)
    {v : ℂ → Lp ℂ 2 μ} (hv : ∀ z, ∀ᵐ ω ∂μ, v z ω = f z ω) :
    DifferentiableAt ℂ v c := by
  have ha : AnalyticSample μ f c 2 := ⟨fun z _ => hm z,hd,h.bound⟩
  obtain ⟨M,hM,hb⟩ := h 1
  let d := AnalyticSample.slopeAt f c
  have hm' : AEStronglyMeasurable d μ := ha.slope_measurable (mem_ball_self zero_lt_two)
  have h₀ : ∀ᵐ ω ∂μ, ‖d ω‖^2 ≤ M ω := by
    filter_upwards [hb,hd] with ω hω he
    simpa only [dslope_same,d,AnalyticSample.slopeAt] using disk_slope he hω (mem_ball_self zero_lt_two)
  have hi : MemLp d 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm hm').mpr
    refine hM.mono' (hm'.norm.pow 2) ?_
    filter_upwards [h₀] with ω he
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  let D := hi.toLp d
  have hh : ∀ᵐ ω ∂μ, D ω = d ω := hi.coeFn_toLp
  let u := fun z ω => slope (fun t => f t ω) c z
  have he (z : ℂ) :
      ‖slope v c z-D‖^2 = ∫ ω, ‖u z ω-d ω‖^2 ∂μ := by
    apply l2_squared
    rw [slope_def_module]
    filter_upwards [Lp.coeFn_sub ((z-c)⁻¹ • (v z-v c)) D,Lp.coeFn_smul (z-c)⁻¹ (v z-v c),
      Lp.coeFn_sub (v z) (v c),hh,hv z,hv c] with ω h₁ h₂ h₃ h₄ h₅ h₆
    simp only [h₁,h₂,h₃,h₄,h₅,h₆,Pi.sub_apply,Pi.smul_apply,u,slope_def_module]
  have ht : Tendsto (fun z => ∫ ω, ‖u z ω-d ω‖^2 ∂μ) (𝓝[≠] c) (𝓝 0) := by
    rw [← integral_zero Ω ℝ (μ:=μ)]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ω => 4*M ω) (.of_forall fun z => ?_) ?_ (hM.const_mul 4) ?_
    · have hu : AEStronglyMeasurable (u z) μ := by
        simp only [u,slope_def_module]
        exact (aestronglyMeasurable_const (b:=(z-c)⁻¹)).smul ((hm z).sub (hm c))
      exact (hu.sub hm').norm.pow 2
    · filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds c zero_lt_two),
        self_mem_nhdsWithin] with z hz hne
      filter_upwards [hb,hd,h₀] with ω hω he h₁
      have h₂ := disk_slope he hω hz
      rw [dslope_of_ne _ (show z ≠ c from hne)] at h₂
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
      change ‖u z ω‖^2 ≤ M ω at h₂
      nlinarith only [h₁,h₂,sq_nonneg (‖u z ω‖-‖d ω‖)]
    filter_upwards [hd] with ω hω
    have hu : Tendsto (fun z => u z ω) (𝓝[≠] c) (𝓝 (d ω)) :=
      (hω.differentiableAt (ball_mem_nhds _ zero_lt_two)).hasDerivAt.tendsto_slope
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hu).pow 2
  apply HasDerivAt.differentiableAt (f':=D)
  rw [hasDerivAt_iff_tendsto_slope,tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [← he] at ht
  simpa only [Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using ht.sqrt

end Kpz.Profile.UniformColour.Certificate.Square.Disk
