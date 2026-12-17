import Kpz.ModeExclusion.Gaussian
import Kpz.ModeExclusion.Hermites

/-!
# From the white-noise law to Hilbert-space block observables

One-time Gaussian marginals, independence of disjoint blocks, and
continuous paths suffice. Identical distributions ensure uniform
integrability, so continuous functions of a single charge give
continuous vectors in the Hilbert space whenever their second
moments are finite.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion

open scoped ENNReal NNReal RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ}
variable {r : ℝ≥0}

variable {Z : ℝ → Ω → ℝ}

/-- The information needed about one stationary snapshot of a block
charge. For Brownian spatial increments it follows immediately from
the independent Gaussian increments and the continuous paths. -/
structure WhiteNoise (μ : Measure Ω) (Z : ℝ → Ω → ℝ) (r : ℝ≥0) : Prop where
  marginal : ∀ x, HasLaw (Z x) (gaussianReal 0 r) μ
  disjoint : ∀ x y, (r:ℝ) ≤ |x-y| → IndepFun (Z x) (Z y) μ
  paths : ∀ᵐ ω ∂μ, Continuous fun x => Z x ω

omit [IsProbabilityMeasure μ] in
lemma inner_cast (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) :
    ⟪hx.toLp X,hy.toLp Y⟫ = ∫ ω, X ω * Y ω ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hx.coeFn_toLp,hy.coeFn_toLp] with ω a b
  rw [a,b,Real.inner_apply]

theorem lp_continuous (hz : ∀ x, MemLp (Z x) 2 μ)
    (he : ∀ x y, IdentDistrib (Z x) (Z y) μ μ)
    (hp : ∀ᵐ ω ∂μ, Continuous fun x => Z x ω) :
    Continuous fun x => (hz x).toLp (Z x) := by
  have hu := ProbabilityTheory.MemLp.uniformIntegrable_of_identDistrib
    (f:=Z) (j:=0) (by norm_num : (1:ℝ≥0∞) ≤ 2) (by norm_num) (hz 0) (fun x => he x 0)
  refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_seq_tendsto.mpr fun u hux => ?_
  have h := tendsto_Lp_finite_of_tendsto_ae (by norm_num : (1:ℝ≥0∞) ≤ 2) (by norm_num)
    (f:=fun n => Z (u n)) (fun n => (hz (u n)).aestronglyMeasurable)
    (hz x) (hu.unifIntegrable.comp u)
    (hp.mono fun ω hω => (hω.tendsto x).comp hux)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [Function.comp_apply,← MemLp.toLp_sub,Lp.norm_toLp]
  simpa only [Function.comp_def,ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

theorem WhiteNoise.observable (hz : WhiteNoise μ Z r) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hf : ∀ x, MemLp (φ ∘ Z x) 2 μ) (h0 : ∀ x, ∫ ω, φ (Z x ω) ∂μ = 0)
    {M : ℝ} (hm : ∀ x, raw μ (φ ∘ Z x) 2 ≤ M) :
    WhiteBlock (fun x => (hf x).toLp (φ ∘ Z x)) r M := by
  refine ⟨lp_continuous hf
    (fun x y => ((hz.marginal x).identDistrib (hz.marginal y)).comp hφ.measurable)
    (hz.paths.mono fun _ h => hφ.comp h),?_,?_⟩
  · intro x
    rw [← real_inner_self_eq_norm_sq,inner_cast]
    simpa only [sq,raw] using hm x
  · intro x y hxy
    have hi := (hz.disjoint x y hxy).comp hφ.measurable hφ.measurable
    rw [inner_cast]
    exact (hi.integral_mul_eq_mul_integral (hf x).aestronglyMeasurable
      (hf y).aestronglyMeasurable).trans (by simp [h0])

end Kpz.ModeExclusion
