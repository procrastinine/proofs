import Kpz.ModeExclusion.Stationary
import Kpz.ModeExclusion.MeanLimit

/-!
# Exclusion of finite and countable mixtures from block measurements

It suffices to have agreement in law separately for each displaced
block difference. The auxiliary Gaussian variable can have any
variance, even one varying with both the displacement and time.
Convergence in probability of the proposed independent series suffices.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion

open scoped ENNReal NNReal RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ}
variable {r : ℝ≥0}

variable {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    {ι : Type*} {α w : ι → ℝ} {Z : ι → Process Ω} {B : Process Ω'}

def modeSum (α : ι → ℝ) (Z : ι → Process Ω) (t x : ℝ) (s : Finset ι) : Ω → ℝ :=
  ∑ i ∈ s, α i • change (Z i) t x

/-- Each block-difference law is realized by a sum of independent
modes plus an independent centered Gaussian variable. -/
def IndependentSum (μ : Measure Ω) (Z : ι → Process Ω) (α : ι → ℝ)
    (ν : Measure Ω') (B : Process Ω') : Prop :=
  ∀ t x : ℝ, 0 < t →
    iIndepFun (fun i => change (Z i) t x) μ ∧
    ∃ (G R : Ω → ℝ) (σ : ℝ≥0), HasLaw G (gaussianReal 0 σ) μ ∧
      (∀ s : Finset ι, IndepFun G (modeSum α Z t x s) μ) ∧
      TendstoInMeasure μ (fun s => G + modeSum α Z t x s) atTop R ∧
      IdentDistrib R (B t x) μ ν

variable [Countable ι]

theorem IndependentSum.cumulants (h : IndependentSum μ Z α ν B)
    (hs : Summable fun i => α i ^ 2) (hz : ∀ i, Stationary μ (Z i) r)
    (t x : ℝ) (ht : 0 < t) :
    HasSum (fun i => α i ^ 4 * statistic μ (change (Z i)) t x) (statistic ν B t x) := by
  obtain ⟨hi,G,R,σ,hg,ho,hl,he⟩ := h t x ht
  let D := fun i => change (Z i) t x
  have hc : ∀ i, Centered μ (D i) := fun i => (hz i).centered ht x
  have h₂ : Summable fun i => raw μ (α i • D i) 2 := by
    refine Summable.of_nonneg_of_le (fun _ => raw_nonnegative (by decide : Even 2))
      (fun i => ?_) (hs.mul_right (4*(r:ℝ)))
    rw [raw_scale]
    exact mul_le_mul_of_nonneg_left ((hz i).variance ht x) (sq_nonneg _)
  have h₄ : Summable fun i => cumulant μ (α i • D i) := by
    refine Summable.of_norm_bounded
      ((summable_fourth hs).mul_right (14*budget r + 12*(budget r)^2)) fun i => ?_
    rw [cumulant_scale,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ α i^4),Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hz i).cumulant_bound ht x) (by positivity)
  have hlim := independent_limit (fun i => (hc i).scale (α i)) (independent_scale hc hi α)
    h₂ h₄ (Normal.centered hg) (Normal.cumulant_zero hg) ho hl
  simpa only [statistic,cumulant_scale,D,same_cumulant he] using hlim

/-- A signal present on a continuum of velocities excludes every
square-summable independent sum of localized stationary modes. -/
theorem Persistent.no_independent_sum {P : Pulse} (h : Persistent (P.signal (statistic ν B)))
    (hr : 0 < r) (hs : Summable fun i => α i ^ 2)
    (hz : ∀ i, Stationary μ (Z i) r)
    (hd : ∀ i, Resampled μ (Z i) (w i) r) :
    ¬ IndependentSum μ Z α ν B :=
  fun he => excludes_components P h (by exact_mod_cast hr : 0 < (r:ℝ))
    (budget_nonneg r) hs (fun i _ ht => (hz i).components ht)
    (fun i => (hd i).localizes) (he.cumulants hs hz)

omit [Countable ι] in
theorem IndependentSum.of_finite [Fintype ι]
    (hi : ∀ t x : ℝ, 0 < t → iIndepFun (fun i => change (Z i) t x) μ)
    (he : ∀ t x : ℝ, 0 < t → IdentDistrib (modeSum α Z t x univ) (B t x) μ ν) :
    IndependentSum μ Z α ν B := by
  intro t x ht
  refine ⟨hi t x ht,0,_,0,?_,?_,?_,he t x ht⟩
  · rw [gaussianReal_zero_var]
    exact ⟨aemeasurable_const,by simp [Pi.zero_def]⟩
  · exact fun _ => indepFun_const_left _ _
  · intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (univ : Finset ι)] with s hs
    have e : s = univ := univ_subset_iff.mp hs
    simp [e,not_le.mpr hε]

/-- Finite sums of normalized slopes, including opposite chiralities,
are the case of an eventually constant sequence of partial sums. -/
theorem Persistent.no_finite_sum [Fintype ι] {P : Pulse}
    (h : Persistent (P.signal (statistic ν B))) (hr : 0 < r)
    (hz : ∀ i, Stationary μ (Z i) r) (hd : ∀ i, Resampled μ (Z i) (w i) r)
    (hi : ∀ t x : ℝ, 0 < t → iIndepFun (fun i => change (Z i) t x) μ) (α : ι → ℝ) :
    ¬ ∀ t x : ℝ, 0 < t → IdentDistrib (modeSum α Z t x univ) (B t x) μ ν := by
  intro he
  exact h.no_independent_sum hr (hasSum_fintype fun i => α i ^ 2).summable hz hd
    (IndependentSum.of_finite hi he)

end Kpz.ModeExclusion
