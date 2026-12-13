module

public import Kpz.Profile.WaveSquareClip
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# Passing continuous observables through a weak limit

Uniform second moments allow unbounded complex test functions. The
bounds are also inherited by the limit law. These facts are used on
the spaces of entire edge curves and their products.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Metric
open scoped Topology ENNReal BoundedContinuousFunction

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
  {C : ℝ}

theorem weak_moment (ht : Tendsto μ atTop (𝓝 ν))
    {f : X → ℝ} (hc : Continuous f) (hp : ∀ x, 0 ≤ f x)
    (hi : ∀ᶠ j in atTop, Integrable f (μ j : Measure X))
    (hb : ∀ᶠ j in atTop, (∫ x, f x ∂(μ j : Measure X)) ≤ C) :
    Integrable f (ν : Measure X) ∧ (∫ x, f x ∂(ν : Measure X)) ≤ C := by
  let g (k : ℕ) : X →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x => min (f x) (k:ℝ),hc.min continuous_const⟩ k (by
      intro x y
      change dist (min (f x) (k:ℝ)) (min (f y) (k:ℝ)) ≤ _
      rw [Real.dist_eq,abs_le]
      have hx := le_min (hp x) (Nat.cast_nonneg (α := ℝ) k)
      have hy := le_min (hp y) (Nat.cast_nonneg (α := ℝ) k)
      constructor <;> linarith only [hx,hy,min_le_right (f x) (k:ℝ),min_le_right (f y) (k:ℝ)])
  have hg (k : ℕ) : (∫ x, g k x ∂(ν : Measure X)) ≤ C := by
    apply le_of_tendsto (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht (g k))
    filter_upwards [hi,hb] with j hi' hb'
    exact (integral_mono ((g k).integrable (μ j : Measure X)) hi'
      (fun x => min_le_left _ _)).trans hb'
  have hl : Tendsto (fun k => ∫⁻ x, ENNReal.ofReal (g k x) ∂(ν : Measure X))
      atTop (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂(ν : Measure X))) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · exact fun k => (g k).continuous.measurable.ennreal_ofReal.aemeasurable
    · exact ae_of_all _ fun x i j hij => ENNReal.ofReal_le_ofReal
        (min_le_min le_rfl (Nat.cast_le.mpr hij))
    · refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f x))]
        with k hk
      exact congrArg ENNReal.ofReal (min_eq_left hk).symm
  have hk : (∫⁻ x, ENNReal.ofReal (f x) ∂(ν : Measure X)) ≤ ENNReal.ofReal C := by
    apply le_of_tendsto hl
    filter_upwards with k
    rw [← ofReal_integral_eq_lintegral_ofReal ((g k).integrable (ν : Measure X))
      (ae_of_all _ fun x => le_min (hp x) (Nat.cast_nonneg k))]
    exact ENNReal.ofReal_le_ofReal (hg k)
  have hn : 0 ≤ C := (integral_nonneg (μ := (ν : Measure X)) (f := g 0)
    (fun x => le_min (hp x) (Nat.cast_nonneg _))).trans (hg 0)
  have hf : Integrable f (ν : Measure X) := ⟨hc.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hp)).mpr (hk.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hp)] at hk
  exact ⟨hf,(ENNReal.ofReal_le_ofReal_iff hn).mp hk⟩

variable {f : X → ℂ}

private def truncated (hc : Continuous f) (B : ℝ) (hB : 0 < B) : X →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound ⟨clip B ∘ f,(clip_continuous hB).comp hc⟩
    (B+B) (by
      intro x y
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (add_le_add
        ((clip_le hB (f x)).trans (min_le_left _ _))
        ((clip_le hB (f y)).trans (min_le_left _ _))))

lemma integrable_of_square (hc : Continuous f)
    (hi : Integrable (fun x => ‖f x‖^2) (ν : Measure X)) :
    Integrable f (ν : Measure X) :=
  ((integrable_const (1:ℝ)).add hi).mono' hc.aestronglyMeasurable (ae_of_all _ fun x => by
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖f x‖-1)])

private lemma truncation (hc : Continuous f)
    (hi : Integrable (fun x => ‖f x‖^2) (ν : Measure X))
    (hb : (∫ x, ‖f x‖^2 ∂(ν : Measure X)) ≤ C)
    {B : ℝ} (hB : 0 < B) :
    dist (∫ x, f x ∂(ν : Measure X)) (∫ x, truncated hc B hB x ∂(ν : Measure X)) ≤ 2*C/B := by
  rw [dist_eq_norm,← integral_sub (integrable_of_square hc hi)
    ((truncated hc B hB).integrable (ν : Measure X))]
  refine (norm_integral_le_of_norm_le ((hi.const_mul 2).div_const B) ?_).trans ?_
  · filter_upwards with x
    change ‖f x - clip B (f x)‖ ≤ 2 * ‖f x‖^2 / B
    rcases le_or_gt ‖f x‖ B with h | h
    · rw [clip_id hB h,sub_self,norm_zero]
      positivity
    have hp := (clip_le hB (f x)).trans (min_le_right _ _)
    rw [le_div_iff₀ hB]
    nlinarith [norm_sub_le (f x) (clip B (f x)),
      mul_le_mul_of_nonneg_right (norm_sub_le (f x) (clip B (f x))) hB.le]
  · rw [integral_div,integral_const_mul]
    gcongr

theorem weak_complex (ht : Tendsto μ atTop (𝓝 ν)) (hc : Continuous f)
    (hi : ∀ᶠ j in atTop, Integrable (fun x => ‖f x‖^2) (μ j : Measure X))
    (hb : ∀ᶠ j in atTop, (∫ x, ‖f x‖^2 ∂(μ j : Measure X)) ≤ C) :
    Tendsto (fun j => ∫ x, f x ∂(μ j : Measure X)) atTop (𝓝 (∫ x, f x ∂(ν : Measure X))) := by
  obtain ⟨hi',hb'⟩ := weak_moment ht (hc.norm.pow 2) (fun x => sq_nonneg _) hi hb
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨B,hB,hB'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (((tendsto_const_nhds (x := 2*C)).div_atTop tendsto_id).eventually
      (gt_mem_nhds (show 0 < ε/3 by positivity)))).exists
  let g := truncated hc B hB
  have hg := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp ht g
  filter_upwards [hi,hb,Metric.tendsto_nhds.mp hg (ε/3) (by positivity)]
    with j hj hk hl
  apply lt_of_le_of_lt (dist_triangle4 _ (∫ x, g x ∂(μ j : Measure X))
    (∫ x, g x ∂(ν : Measure X)) _)
  have hm := truncation hc hj hk hB
  have hn := truncation hc hi' hb' hB
  rw [dist_comm] at hn
  change 2*C/B < ε/3 at hB'
  dsimp [g] at *
  linarith

end Kpz.Profile.UniformColour.Certificate.Square.Disk
