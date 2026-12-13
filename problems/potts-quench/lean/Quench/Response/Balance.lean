module

public import Quench.Response.BlockBand

/-!
# Positive energy and detailed balance

On the positive energy side, subtracting the reversed spectrum from the
forward spectrum gives a positive measure. Above one unit of scaled energy
it retains a fixed fraction of the forward measure. These are the only
ordering properties needed for the frequency-band argument.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology
open scoped ENNReal

namespace Quench

def upward : Set Lab := {q | 0 < q.2}

def forward (ν : Measure Lab) := ν.restrict upward

def reversed (ν : Measure Lab) := (ν.map Neg.neg).restrict upward

def imbalance (ν : Measure Lab) := forward ν - reversed ν

/-- A frequency measured at scaled energy E has microscopic Boltzmann
factor exp(−τ E) when τ is the inverse temperature in scaled units. -/
def DetailedBalance (ν : Measure Lab) (τ : ℝ) : Prop :=
  ν.map Neg.neg = ν.withDensity (fun q => ENNReal.ofReal (Real.exp (-τ*q.2)))

structure Passive (ν : Measure Lab) : Prop where
  positive : reversed ν ≤ forward ν
  high : ∀ S : Set Lab, MeasurableSet S → (∀ q ∈ S, 1 ≤ |q.2|) →
    reversed ν S + reversed ν S ≤ forward ν S

variable {ν : Measure Lab} {τ : ℝ}

theorem upward_measurable : MeasurableSet upward :=
  measurableSet_lt measurable_const measurable_snd

theorem forward_le (ν : Measure Lab) : forward ν ≤ ν := Measure.restrict_le_self

theorem imbalance_le (ν : Measure Lab) : imbalance ν ≤ ν :=
  Measure.sub_le.trans (forward_le ν)

instance (ν : Measure Lab) [IsFiniteMeasure ν] : IsFiniteMeasure (forward ν) :=
  isFiniteMeasure_of_le ν (forward_le ν)

instance (ν : Measure Lab) [IsFiniteMeasure ν] : IsFiniteMeasure (reversed ν) := by
  unfold reversed
  infer_instance

instance (ν : Measure Lab) [IsFiniteMeasure ν] : IsFiniteMeasure (imbalance ν) :=
  isFiniteMeasure_of_le ν (imbalance_le ν)

theorem imbalance_upward (ν : Measure Lab) : ∀ᵐ q ∂imbalance ν, 0 < q.2 :=
  ae_mono (show imbalance ν ≤ forward ν from Measure.sub_le)
    (ae_restrict_mem upward_measurable)

theorem passive_ground (h : ∀ᵐ q ∂ν, 0 ≤ q.2) : Passive ν := by
  have he : reversed ν = 0 := by
    rw [reversed,Measure.restrict_eq_zero,Measure.map_apply measurable_neg upward_measurable]
    rw [ae_iff] at h
    simpa [upward,preimage,not_le] using h
  constructor
  · rw [he]; exact Measure.zero_le _
  intro S _ _
  simp [he]

theorem DetailedBalance.passive (h : DetailedBalance ν τ) (hτ : 1 ≤ τ) : Passive ν := by
  have ht : 0 ≤ τ := zero_le_one.trans hτ
  constructor
  · apply Measure.le_iff.mpr
    intro S hs
    rw [reversed,forward,Measure.restrict_apply hs,Measure.restrict_apply hs,h,
      withDensity_apply _ (hs.inter upward_measurable), ← setLIntegral_one]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem (hs.inter upward_measurable)] with q hq
    exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (le_of_lt hq.2)))
  intro S hs hb
  have hm : Measurable (fun q : Lab => ENNReal.ofReal (Real.exp (-τ*q.2))) := by fun_prop
  rw [reversed,forward,Measure.restrict_apply hs,Measure.restrict_apply hs,h,
    withDensity_apply _ (hs.inter upward_measurable), ← lintegral_add_left hm,
    ← setLIntegral_one]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem (hs.inter upward_measurable)] with q hq
  have hp : 0 < q.2 := hq.2
  have he := hb q hq.1
  rw [abs_of_pos hp] at he
  have h₁ : 2 ≤ Real.exp (τ*q.2) := by
    have := one_le_mul_of_one_le_of_one_le hτ he
    linarith [Real.add_one_le_exp (τ*q.2)]
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ENNReal.ofReal_le_one,
    neg_mul,Real.exp_neg,← two_mul,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul]
  exact h₁

variable [IsFiniteMeasure ν]

theorem Passive.sum (h : Passive ν) : imbalance ν + reversed ν = forward ν :=
  Measure.sub_add_cancel_of_le h.positive

theorem Passive.retained (h : Passive ν) {S : Set Lab} (hs : MeasurableSet S)
    (hb : ∀ q ∈ S, 1 ≤ |q.2|) : forward ν S ≤ imbalance ν S + imbalance ν S := by
  have he := congrArg (fun μ : Measure Lab => μ S) h.sum
  simp only [add_apply] at he
  have hr : reversed ν S ≤ imbalance ν S :=
    ENNReal.le_of_add_le_add_right (measure_ne_top _ _) ((h.high S hs hb).trans_eq he.symm)
  exact he.symm.le.trans (add_le_add le_rfl hr)

theorem Passive.integral_odd (h : Passive ν) {F : Lab → ℂ} (hi : Integrable F ν)
    (hc : Measurable F) (ho : ∀ q, F (-q) = -F q) (hz : ∀ q, q.2 = 0 → F q = 0) :
    (∫ q, F q ∂imbalance ν) = ∫ q, F q ∂ν := by
  have he : (∫ q, F q ∂imbalance ν) + (∫ q, F q ∂reversed ν) = ∫ q, F q ∂forward ν := by
    rw [← integral_add_measure (hi.mono_measure (imbalance_le ν))
      (hi.mono_measure (h.positive.trans (forward_le ν))),h.sum]
  have hr : (∫ q, F q ∂reversed ν) = -(∫ q in upwardᶜ, F q ∂ν) := by
    rw [reversed,Measure.restrict_map measurable_neg upward_measurable,
      integral_map measurable_neg.aemeasurable hc.aestronglyMeasurable]
    simp only [ho,integral_neg]
    congr 1
    rw [← integral_indicator (upward_measurable.preimage measurable_neg),
      ← integral_indicator upward_measurable.compl]
    apply integral_congr_ae
    refine ae_of_all _ fun q => ?_
    rcases lt_trichotomy q.2 0 with hq | hq | hq
    · simp [upward,hq,not_lt.mpr hq.le]
    · simp [upward,hq,hz q hq]
    · simp [upward,hq,not_lt.mpr hq.le]
  rw [hr,forward] at he
  rw [← integral_add_compl upward_measurable hi]
  exact sub_eq_iff_eq_add.mp (by rwa [sub_eq_add_neg])

end Quench
end
