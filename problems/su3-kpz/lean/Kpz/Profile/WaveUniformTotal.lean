import Kpz.Profile.WaveUniformLaw

/-!
# Uniform convergence on the spatial axis and exclusion of all dilations

Convergence of the total masses and pointwise convergence away from
the origin upgrade the quotient convergence to convergence in integral
norm. This controls the covariance uniformly on the entire spatial axis.
The Fourier gap can be tested on a common finite set, and also gives
the infimum over all widths of the uniform error on one interval.
-/

noncomputable section

open Real Set Filter MeasureTheory FourierTransform
open scoped Topology ENNReal

namespace Kpz.Profile.UniformColour

open Painleve

open Kpz.Setting Kpz.Transport
variable {g : ℝ → ℝ} {G : ℕ → ℝ → ℝ} {μ : ProbabilityMeasure ℝ}
  {P : ℕ → ProbabilityMeasure ℝ}

namespace Converges

variable (h : Converges G P g μ)
include h

theorem integral_norm :
    Tendsto (fun d => ∫ x, |G d x - g x|) atTop (𝓝 0) := by
  let m : ℕ → ℝ → ℝ := fun d x => min (G d x) (g x)
  have hm : ∀ᶠ d in atTop, Integrable (m d) := by
    filter_upwards [h.sequence] with d hd
    exact h.target.integrable.mono' (hd.1.measurable.min h.target.measurable).aestronglyMeasurable
      (.of_forall fun x => by
        rw [Real.norm_of_nonneg (le_min (hd.1.nonneg x) (h.target.nonneg x))]
        exact min_le_right _ _)
  have ht : Tendsto (fun d => ∫ x, m d x) atTop (𝓝 (∫ x, g x)) := by
    refine tendsto_integral_filter_of_dominated_convergence g
      (hm.mono fun _ hi => hi.aestronglyMeasurable) ?_ h.target.integrable ?_
    · filter_upwards [h.sequence] with d hd
      exact .of_forall fun x => by
        unfold m
        rw [Real.norm_of_nonneg (le_min (hd.1.nonneg x) (h.target.nonneg x))]
        exact min_le_right _ _
    have hz : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
    filter_upwards [hz] with x hx
    simpa only [m,min_self] using (h.away hx).min (tendsto_const_nhds (x:=g x))
  have hu := ((mass_limit h.covariance).add_const (∫ x, g x)).sub (ht.const_mul 2)
  rw [← two_mul,sub_self] at hu
  refine hu.congr' ?_
  filter_upwards [h.sequence,hm] with d hd hm'
  have h₁ : Integrable (fun x => G d x + g x) volume :=
    hd.1.integrable.add h.target.integrable
  have h₂ : Integrable (fun x => 2*m d x) volume := hm'.const_mul (2:ℝ)
  rw [← integral_add hd.1.integrable h.target.integrable,← integral_const_mul,
    ← integral_sub h₁ h₂]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only [m]
  rcases le_total (G d x) (g x) with he|he
  · rw [abs_of_nonpos (sub_nonpos.mpr he),min_eq_left he]
    ring
  rw [abs_of_nonneg (sub_nonneg.mpr he),min_eq_right he]
  ring

theorem uniform : TendstoUniformly (fun d => gamma (G d)) (gamma g) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε he
  have hu := h.integral_norm.div_const π
  rw [zero_div] at hu
  filter_upwards [h.sequence,hu.eventually_lt_const he] with d hd hm
  intro x
  have hs : gamma (G d-g) x = gamma (G d) x - gamma g x := by
    simp only [gamma_eq,Pi.sub_apply,mul_sub]
    rw [integral_sub (cosine_integrable hd.1.integrable x)
      (cosine_integrable h.target.integrable x),sub_div]
  rw [Real.dist_eq,abs_sub_comm,← hs]
  exact (gamma_bound (hd.1.integrable.sub h.target.integrable) x).trans_lt hm

theorem finite_test {F W : ℝ → ℝ} (ht : TwoTails F W)
    (hf : Shape (density F 2)) (hw : Shape (density W 1))
    (he : response g = cosine (density F 2)) :
    EventualGap (fun d => response (G d)) (cosine (density W 1)) := by
  apply (finite_fourier_gap ht hf hw).stable
  intro q _
  rw [← he]
  exact h.response_limit _

end Converges

lemma EventualGap.inf_sup {U : ℕ → ℝ → ℝ} {W : ℝ → ℝ}
    (h : EventualGap U W) (hc : ∀ᶠ d in atTop, Continuous (U d)) (hw : Continuous W) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀,
      δ ≤ ⨅ a : Ioi (0:ℝ), ⨆ k : Icc (0:ℝ) K, |U d k.val - W (a.val*k.val)| := by
  obtain ⟨K,δ,hK,hδ,d₁,ht⟩ := h.interval
  obtain ⟨d₂,hh⟩ := eventually_atTop.mp hc
  refine ⟨K,δ,hK,hδ,max d₁ d₂,fun d hd => ?_⟩
  have : Nonempty (Ioi (0:ℝ)) := ⟨⟨1,by simp⟩⟩
  apply le_ciInf
  intro a
  obtain ⟨k,hk,he⟩ := ht d ((le_max_left _ _).trans hd) _ a.property
  have hcont : Continuous (fun x => |U d x - W (a.val*x)|) :=
    ((hh d ((le_max_right _ _).trans hd)).sub (hw.comp (continuous_const.mul continuous_id))).abs
  refine he.trans (le_ciSup (f:=fun k : Icc (0:ℝ) K => |U d k.val - W (a.val*k.val)|)
    ?_ ⟨k,hk⟩)
  refine ((isCompact_Icc : IsCompact (Icc (0:ℝ) K)).bddAbove_image hcont.continuousOn).mono ?_
  rintro _ ⟨x,rfl⟩
  exact ⟨x.val,x.property,rfl⟩

end Kpz.Profile.UniformColour
