module

public import Kpz.Profile.WaveMomentumTime
public import Kpz.Profile.WaveUniformCut
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Testing the rescaled dynamics on a single packet

The packet has momentum density exp(−|k|)/2. A scalar characteristic
function at each momentum is enough to pass to its space-time
correlations. No rate in the characteristic function or bound on a
moment of the frequency is required.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Clock

/-- A probability density with no zeros, so that the packet can later
be used to recover the infinite measure. -/
def packetDensity (k : ℝ) := exp (-|k|) / 2

lemma packetDensity_pos (k : ℝ) : 0 < packetDensity k := by
  unfold packetDensity
  positivity

def packetMeasure : Measure ℝ :=
  volume.withDensity (fun k : ℝ => ENNReal.ofReal (packetDensity k))

instance : IsProbabilityMeasure packetMeasure := by
  have h : (∫ k, packetDensity k) = 1 := by
    unfold packetDensity
    rw [integral_div,integral_comp_abs (f := fun x => exp (-x)),integral_exp_neg_Ioi]
    norm_num
  have h' : Integrable packetDensity :=
    Integrable.of_integral_ne_zero (h.trans_ne one_ne_zero)
  constructor
  rw [packetMeasure,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal h' (.of_forall fun k => (packetDensity_pos k).le),
    h,ENNReal.ofReal_one]

lemma packet_ae_ne : ∀ᵐ k ∂packetMeasure, k ≠ 0 := by
  unfold packetMeasure
  rw [ae_iff]
  simp

variable {M : ℝ → ℝ → ℂ} {μ : ProbabilityMeasure ℝ}

/-- The microscopic time characteristic function at momentum k. Its
scaling limit is assumed only at the single momentum scale k → 0. -/
structure ScalarLimit (M : ℝ → ℝ → ℂ) (μ : ProbabilityMeasure ℝ) : Prop where
  measurable : ∀ t, Measurable fun k => M k t
  bounded : ∀ k t, ‖M k t‖ ≤ 1
  small : ∀ t, Tendsto (fun k => M k (t / time k)) (𝓝[≠] 0)
    (𝓝 (charFun (μ : Measure ℝ) t))

/-- The correlation of the same finite packet with its spatial and
temporal translates. The momentum of the reversed translation is −k. -/
def packetCorrelation (M : ℝ → ℝ → ℂ) (N x t : ℝ) :=
  ∫ k, phase (x*(-k)) * M (k/N^2) (t*N^3) ∂packetMeasure

private lemma time_div_square {k N : ℝ} (hN : 0 < N) :
    time (k/N^2) = time k / N^3 := by
  unfold time
  rw [abs_div,abs_of_pos (sq_pos_of_pos hN),Real.div_rpow (abs_nonneg _) (sq_nonneg _),
    ← Real.rpow_natCast N 2,← Real.rpow_mul hN.le]
  norm_num

lemma ScalarLimit.at_scale (h : ScalarLimit M μ) {k : ℝ} (hk : k ≠ 0) (t : ℝ) :
    Tendsto (fun N : ℝ => M (k/N^2) (t*N^3)) atTop
      (𝓝 (charFun (μ : Measure ℝ) (t*time k))) := by
  have hx : Tendsto (fun N : ℝ => k/N^2) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop (by norm_num)),?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with N hN
    exact div_ne_zero hk (by positivity)
  have hu : 0 < time k := Real.rpow_pos_of_pos (abs_pos.mpr hk) _
  refine ((h.small (t*time k)).comp hx).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with N hN
  simp only [Function.comp_apply,time_div_square hN]
  congr 1
  field_simp

theorem ScalarLimit.packet (h : ScalarLimit M μ) (x t : ℝ) :
    Tendsto (fun N => packetCorrelation M N x t) atTop
      (𝓝 (∫ k, phase (x*(-k)) * charFun (μ : Measure ℝ) (t*time k) ∂packetMeasure)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (.of_forall fun N => ?_) (.of_forall fun N => .of_forall fun k => ?_)
    (integrable_const _) ?_
  · exact ((show Measurable fun k : ℝ => phase (x*(-k)) by unfold phase; fun_prop).mul
      ((h.measurable _).comp (show Measurable fun k : ℝ => k/N^2 by fun_prop))).aestronglyMeasurable
  · rw [norm_mul,phase,Complex.norm_exp_I_mul_ofReal,one_mul]
    exact h.bounded _ _
  filter_upwards [packet_ae_ne] with k hk
  exact tendsto_const_nhds.mul (h.at_scale hk t)

end Kpz.Profile.UniformColour.Certificate.Clock
