module

public import Kpz.Profile.WaveSquareBand
public import Kpz.Profile.WaveSquareRotorMoments
public import Kpz.Profile.WaveSquareAnalyticMean

/-!
# Random continuous kernels

At a factored table the conjugated sign operator has a continuous
correction to its partial trace. Off that measurable set the correction
is defined to be zero. Its second moment follows from an annulus bound
using the local moments of the matrix curves.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric Filter
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Square.Circle

open Disk

variable {n : ℕ} {A : Table n} {μ : Measure (Table n)}

open scoped Classical in
def sample (A : Table n) : Kernels :=
  if h : A.Factorization then correction (h.holomorphic 1) else 0

lemma sample_of (h : A.Factorization) : sample A = correction (h.holomorphic 1) := by
  rw [sample,dite_eq_left h]

lemma sample_value (h : A.Factorization) (x y : Point) :
    (mode 1 y - mode 1 x) * sample A (x,y) =
      2 * mode 1 y * (Table.observation 1 (mode 1 x,mode 1 y) A -
        Table.observation 1 (mode 1 x,mode 1 x) A) := by
  rw [sample_of h,correction_value]

lemma sample_measurable : Measurable (sample (n:=n)) := by
  classical
  apply ContinuousMap.measurable_iff_eval.mpr
  rintro ⟨x,y⟩
  let a := mode 1 x
  let b := mode 1 y
  let F := fun A : Table n => fun z => Table.observation 1 (a,z) A
  let G := fun z A => if A ∈ {B : Table n | B.Factorization} then
    2*b*slope (F A) a z else 0
  have hg (z : ℂ) : Measurable (G z) := by
    have hh : Measurable (fun A => 2*b*slope (F A) a z) := by
      simp only [F,slope_def_module,smul_eq_mul]
      exact measurable_const.mul (measurable_const.mul
        ((Table.observation_continuous _ _).measurable.sub
          (Table.observation_continuous _ _).measurable))
    exact Measurable.ite Table.closed.measurableSet hh measurable_const
  apply measurable_of_tendsto_metrizable' (𝓝[≠] b) hg
  apply tendsto_pi_nhds.mpr
  intro A
  by_cases h : A.Factorization
  · have hd (z : ℂ) (hz : z ≠ 0) : DifferentiableAt ℂ (F A) z :=
      ((h.holomorphic 1).differentiableAt (punctured.mem_nhds
        (show (a,z) ∈ nonzero from ⟨active _ _,hz⟩))).comp z
          ((differentiableAt_const _).prodMk differentiableAt_id)
    have he : Tendsto (slope (F A) a) (𝓝[≠] b) (𝓝 (dslope (F A) a b)) := by
      by_cases hp : b = a
      · rw [hp,dslope_same]
        exact hasDerivAt_iff_tendsto_slope.mp (hd a (active _ _)).hasDerivAt
      exact (((continuousAt_dslope_of_ne hp).mpr (hd b (active _ _)).continuousAt).tendsto.mono_left
        nhdsWithin_le_nhds).congr'
        ((dslope_eventuallyEq_slope_of_ne _ hp).filter_mono nhdsWithin_le_nhds)
    simpa only [G,mem_ofPred_eq,h,ite_true,sample_of h,correction,ContinuousMap.coe_mk,a,b,F] using he.const_mul (2*b)
  simpa only [G,mem_ofPred_eq,h,ite_false,sample,dite_false,ContinuousMap.zero_apply] using
    (tendsto_const_nhds (x := (0:ℂ)) (f := 𝓝[≠] b))

lemma coordinate_bound {z : ℂ} (h₁ : 1/2 ≤ ‖z‖) (h₂ : ‖z‖ ≤ 3/2) :
    ‖near 1 z‖ ≤ 3 ∧ ‖far 1 z‖ ≤ 3 := by
  constructor
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_neg,norm_one,norm_div,Complex.ofReal_one,norm_one,div_one]
    linarith
  refine (norm_add_le _ _).trans ?_
  rw [norm_one,norm_div,Complex.ofReal_one,norm_one]
  have he : 1 / ‖z‖ ≤ 2 := (div_le_iff₀ (by linarith : 0 < ‖z‖)).mpr (by linarith)
  linarith

variable [IsFiniteMeasure μ]

lemma band_bound (h : Local μ) : Dominated μ band (Table.observation 1) := by
  have hu := (h.both (s:=band) (f:=Prod.fst) 1 3 fun p hp => coordinate_bound
    (by rw [hp.1]; norm_num) (by rw [hp.1]; norm_num)).2
  have hv := (h.both (s:=band) (f:=Prod.snd) 1 3 fun p hp => coordinate_bound hp.2.1 hp.2.2).1
  exact (hu.mul hv).normalized

lemma sample_square (h : Local μ) (hf : ∀ᵐ A ∂μ, A.Factorization) :
    Integrable (fun A => ‖sample A‖^2) μ := by
  obtain ⟨M,hM,he⟩ := band_bound h 1
  apply (hM.abs.const_mul (8^2)).mono' (sample_measurable.aestronglyMeasurable.norm.pow 2)
  filter_upwards [he,hf] with A hA hh
  have hu : ∀ p ∈ band, ‖Table.observation 1 p A‖ ≤ Real.sqrt |M A| := by
    intro p hp
    apply Real.le_sqrt_of_sq_le
    exact (hA p hp).trans (le_abs_self _)
  change ‖‖sample A‖^2‖ ≤ (8:ℝ)^2 * |M A|
  rw [Real.norm_of_nonneg (sq_nonneg _),sample_of hh]
  apply (pow_le_pow_left₀ (norm_nonneg _) (correction_bound (hh.holomorphic 1) hu) 2).trans
  rw [mul_pow,Real.sq_sqrt (abs_nonneg _)]

lemma sample_integrable (h : Local μ) (hf : ∀ᵐ A ∂μ, A.Factorization) :
    Integrable sample μ := by
  apply ((integrable_const (μ:=μ) (1:ℝ)).add (sample_square h hf)).mono'
    sample_measurable.aestronglyMeasurable
  filter_upwards with A
  change ‖sample A‖ ≤ 1 + ‖sample A‖^2
  nlinarith [sq_nonneg (‖sample A‖-1)]

end Kpz.Profile.UniformColour.Certificate.Square.Circle

