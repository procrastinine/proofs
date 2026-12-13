module

public import Quench.Thermal.Scalar

/-!
# Countably many finite-resolution tests

The momentum cutoff equals one up to M and decreases linearly to
zero at M+1. The bound is uniform in M, but each fixed resolution can
require its own starting scale. It suffices to approach the strip
width through a single increasing sequence of moments.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real

namespace Quench.Thermal

def orderAt (j : ℕ) := π - (1 / ((j:ℝ)+1))

def truncatedMoment (a : ℝ) (M : ℕ) (q : Lab) :=
  ballCut 0 M q.1 * Real.exp (a*|q.1|)

def MomentumReadings (ν : ℕ → Measure Lab) : Prop :=
  ∀ j, ∃ B : ℝ, ∀ M : ℕ, ∀ᶠ i in atTop,
    (∫ q, truncatedMoment (orderAt j) M q ∂ν i) ≤ B

variable {ν : ℕ → Measure Lab} {σ : ℕ → ℝ → FiniteMeasure ℝ}
    {N : ℕ → ℝ} {A c b x a : ℝ} {ρ : ℕ → Measure Transfer}
    {μ : Measure Lab}

theorem orderAt_mem (j : ℕ) : orderAt j ∈ Ioo 0 π := by
  unfold orderAt
  have hh : 1 / ((j:ℝ)+1) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
  exact ⟨by linarith [Real.two_le_pi],sub_lt_self _ (by positivity)⟩

theorem orderAt_limit : Tendsto orderAt atTop (𝓝 π) := by
  unfold orderAt
  simpa using (tendsto_const_nhds (x := π)).sub tendsto_one_div_add_atTop_nhds_zero_nat

theorem truncatedMoment_nonneg (a : ℝ) (M : ℕ) (q : Lab) : 0 ≤ truncatedMoment a M q :=
  mul_nonneg (ballCut_bounds _ _ _).1 (Real.exp_pos _).le

theorem truncatedMoment_le (a : ℝ) (M : ℕ) (q : Lab) :
    truncatedMoment a M q ≤ Real.exp (a*|q.1|) :=
  mul_le_of_le_one_left (Real.exp_pos _).le (ballCut_bounds _ _ _).2

theorem truncatedMoment_continuous (a : ℝ) (M : ℕ) : Continuous (truncatedMoment a M) :=
  ((ballCut_continuous _ _).comp continuous_fst).mul (by fun_prop)

theorem truncatedMoment_controlled (ha : 0 < a) (M : ℕ) :
    Controlled (attenuate 0 (energyWeight (π/2))) (truncatedMoment a M) := by
  let C := Real.exp (a*(M+1)) * (1 + ((M:ℝ)+1))
  refine ⟨truncatedMoment_continuous a M,C*(1+(π/2-0)⁻¹),fun q => ?_⟩
  have hh : truncatedMoment a M q * (1+|q.1|) ≤ C := by
    rcases le_total |q.1| ((M:ℝ)+1) with hq|hq
    · exact mul_le_mul ((truncatedMoment_le _ _ _).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hq ha.le)))
        (add_le_add le_rfl hq) (by positivity) (Real.exp_pos _).le
    · have he : ballCut (0:ℝ) M q.1 = 0 := by
        rw [ballCut,dist_zero_right,Real.norm_eq_abs]
        exact max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hq))
      rw [truncatedMoment,he,zero_mul,zero_mul]
      unfold C
      positivity
  rw [Real.norm_of_nonneg (truncatedMoment_nonneg _ _ _),attenuate,dist_zero_right,
    Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (mul_one _).symm.trans_le (two_axis_bound (abs_nonneg _) (abs_nonneg _)
    (truncatedMoment_nonneg _ _ _) zero_le_one hh (by simp) (half_pos Real.pi_pos))

theorem Chain.truncated_limit (h : Chain ν σ N A c b) [IsFiniteMeasureOnCompacts μ]
    (hl : CompactLimit ν atTop μ) (ha : 0 < a) (M : ℕ) :
    Tendsto (fun i => ∫ q, truncatedMoment a M q ∂ν i) atTop
      (𝓝 (∫ q, truncatedMoment a M q ∂μ)) :=
  hl.attenuated 0 (energyWeight_positive _) (.of_forall fun i => h.energy i
    ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩) (truncatedMoment_controlled ha M)

theorem MomentumReadings.moments (hm : MomentumReadings ν) (h : Chain ν σ N A c b)
    (hc : MidpointCluster ν μ) : ExponentialMoments μ Prod.fst := by
  obtain ⟨_,φ,hφ,hl⟩ := hc
  have hu := h.subsequence hφ
  have he := hu.limit_moments hl
  intro a ha
  obtain ⟨j,hj⟩ := (orderAt_limit.eventually (lt_mem_nhds ha.2)).exists
  obtain ⟨B,hB⟩ := hm j
  let f (q : Lab) := Real.exp (a*|q.1|)
  have hf : Continuous f := by unfold f;fun_prop
  have hi (M : ℕ) := ContinuousOn.integrableOn_compact (μ := μ)
    (isCompact_closedBall (0:Lab) (M:ℝ)) hf.continuousOn
  refine (aecover_closedBall (μ := μ) (x := (0:Lab))
    (tendsto_natCast_atTop_atTop (R := ℝ))).integrable_of_integral_bounded_of_nonneg_ae
    B hi (ae_of_all _ fun _ => (Real.exp_pos _).le) (.of_forall fun M => ?_)
  have hp := (orderAt_mem j).1
  have ht := hu.truncated_limit hl hp M
  have hb := le_of_tendsto ht (hφ.eventually (hB M))
  have hv := (truncatedMoment_controlled hp M).integrable
    (attenuate_integrable (energyWeight_positive _) 0
      (he _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩))
  refine le_trans (setIntegral_mono_on (hi M) hv.integrableOn Metric.isClosed_closedBall.measurableSet ?_)
    ((setIntegral_le_integral hv (ae_of_all _ (truncatedMoment_nonneg _ _))).trans hb)
  intro q hq
  have hp : q.1 ∈ Metric.closedBall (0:ℝ) (M:ℝ) := by
    rw [Metric.mem_closedBall,Prod.dist_eq] at hq
    exact Metric.mem_closedBall.mpr ((le_max_left _ _).trans hq)
  rw [truncatedMoment,ballCut_one hp,one_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hj.le (abs_nonneg _))

theorem Chain.readings (h : Chain ν σ N A c b) (hx : 0 < x) (hx' : x < 1)
    (ht : ThermalLimit σ (profile x)) : MomentumReadings ν := by
  obtain ⟨μ,_,_,hl⟩ := (h.midpoint_criterion hx hx').mp ht
  have he := h.limit_moments hl
  have hm := (h.midpoint_iff hl hx hx').mp ht
  have hp := hm.momentum hx he (show Agree (normalized x) (normalized x) from fun _ _ _ _ => rfl)
  intro j
  have hj := orderAt_mem j
  refine ⟨(∫ q, Real.exp (orderAt j*|q.1|) ∂μ)+1,fun M => ?_⟩
  have hi := hp _ hj
  have hb : (∫ q, truncatedMoment (orderAt j) M q ∂μ) ≤ ∫ q, Real.exp (orderAt j*|q.1|) ∂μ := by
    refine integral_mono (hi.mono' (truncatedMoment_continuous _ _).aestronglyMeasurable
      (ae_of_all _ fun q => ?_)) hi (truncatedMoment_le _ _)
    rw [Real.norm_of_nonneg (truncatedMoment_nonneg _ _ _)]
    exact truncatedMoment_le _ _ _
  exact ((h.truncated_limit hl hj.1 M).eventually
    (gt_mem_nhds (hb.trans_lt (lt_add_one _)))).mono fun _ hh => hh.le

theorem Expansion.readings_criterion (e : Expansion ν ρ N) (h : Chain ν σ N A c b)
    (hn : NormalizedModes σ) (hx : 0 < x) (hx' : x < 1) (hb : b < 1+x) :
    ThermalLimit σ (profile x) ↔
      Tendsto (fun i => ∫ p, phaseError x p ∂ρ i) atTop (𝓝 0) ∧ MomentumReadings ν := by
  have hh := e.criterion h hn hx hx' hb
  rw [e.scalar h x] at hh
  exact ⟨fun ht => ⟨(hh.mp ht).1,h.readings hx hx' ht⟩,
    fun ⟨hp,hm⟩ => hh.mpr ⟨hp,fun _ hc => hm.moments h hc⟩⟩

end Quench.Thermal
end
