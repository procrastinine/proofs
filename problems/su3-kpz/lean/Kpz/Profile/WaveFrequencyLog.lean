import Kpz.Profile.ScatterOpticalModulus
import Kpz.Profile.WaveFrequencyMoment

/-!
# Separating the logarithm at the critical moment

At order four thirds a time dilation converts the leading term
of the response to the integral of the profile divided by momentum.
The singularity at zero contributes exactly one logarithm. The rest
of the integral has a finite limit because the profile is Hölder
continuous at zero and integrable at infinity.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Kpz.Profile

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ ν : ProbabilityMeasure ℝ}

namespace Frequency

def profilePart (G : ℝ → ℝ) (p : ℝ) : ℝ :=
  (G p - (Iic (1:ℝ)).indicator (fun _ => G 0) p)/p

lemma profilePart_measurable (hg : Continuous G) : Measurable (profilePart G) :=
  (hg.measurable.sub (measurable_const.indicator measurableSet_Iic)).div measurable_id

lemma profilePart_low (hg : Continuous G) {L : ℝ}
    (hl : ∀ p y : ℝ, |G p-G y| ≤ L*|p-y|^(1/2:ℝ))
    {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1) :
    IntegrableOn (profilePart G) (Ioc 0 R) ∧
    |∫ p in Ioc 0 R, profilePart G p| ≤ 2*L*R^(1/2:ℝ) := by
  have hi : IntegrableOn (fun p : ℝ => L*p^(-1/2:ℝ)) (Ioc 0 R) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R)
      (by norm_num : (-1:ℝ) < -1/2)).1.const_mul L
  have hb : ∀ᵐ p ∂volume.restrict (Ioc 0 R), ‖profilePart G p‖ ≤ L*p^(-1/2:ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with p hp
    rw [profilePart,indicator_of_mem (show p ∈ Iic (1:ℝ) from hp.2.trans hR'),
      Real.norm_eq_abs,abs_div,abs_of_pos hp.1]
    have he := hl p 0
    rw [sub_zero,abs_of_pos hp.1] at he
    refine (div_le_div_of_nonneg_right he hp.1.le).trans_eq ?_
    rw [div_eq_iff hp.1.ne',mul_assoc,←Real.rpow_add_one hp.1.ne']
    norm_num
  refine ⟨hi.mono' (profilePart_measurable hg).aestronglyMeasurable hb,?_⟩
  rw [←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi hb).trans_eq ?_
  rw [integral_const_mul,← intervalIntegral.integral_of_le hR.le,integral_rpow
    (Or.inl (by norm_num)), show (-1/2:ℝ)+1 = 1/2 by norm_num,
    Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0)]
  ring

lemma profilePart_integrable (hg : Continuous G) (hi : Integrable G) {L : ℝ}
    (hl : ∀ p y : ℝ, |G p-G y| ≤ L*|p-y|^(1/2:ℝ)) :
    IntegrableOn (profilePart G) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num)]
  refine (profilePart_low hg hl zero_lt_one le_rfl).1.union ?_
  refine hi.norm.integrableOn.mono' (profilePart_measurable hg).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
  have hp' : 1 < p := hp
  rw [profilePart,indicator_of_notMem (show p ∉ Iic (1:ℝ) from not_le.mpr hp'),
    sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_of_pos (zero_lt_one.trans hp')]
  exact div_le_self (abs_nonneg _) hp'.le

lemma profilePart_limit (hg : Continuous G) (hi : Integrable G) {L : ℝ}
    (hl : ∀ p y : ℝ, |G p-G y| ≤ L*|p-y|^(1/2:ℝ))
    {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1) :
    |(∫ p in Ioi R, G p/p) - G 0 * log (1/R) -
      (∫ p in Ioi 0, profilePart G p)| ≤ 2*L*R^(1/2:ℝ) := by
  have hi' := profilePart_integrable hg hi hl
  have h₀ := profilePart_low hg hl hR hR'
  have h₁ := hi'.mono_set (Ioi_subset_Ioi hR.le)
  have hc : IntegrableOn (fun p : ℝ => G 0 / p) (Ioc R 1) :=
    (show ContinuousOn (fun p => G 0 / p) (Icc R 1) from
      ContinuousOn.div continuousOn_const continuousOn_id (fun _ hp => (hR.trans_le hp.1).ne')).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hc' : IntegrableOn ((Iic (1:ℝ)).indicator (fun p => G 0 / p)) (Ioi R) := by
    rw [IntegrableOn,integrable_indicator_iff measurableSet_Iic,IntegrableOn,Measure.restrict_restrict
      measurableSet_Iic,Iic_inter_Ioi]
    exact hc
  have he : (fun p => G p / p) = profilePart G + (Iic (1:ℝ)).indicator (fun p => G 0 / p) := by
    funext p
    simp only [Pi.add_apply,profilePart,indicator]
    split <;> ring
  have ho := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h₀.1 h₁
  rw [Ioc_union_Ioi_eq_Ioi hR.le] at ho
  rw [he,integral_add' h₁ hc',integral_indicator measurableSet_Iic,Measure.restrict_restrict
    measurableSet_Iic,Iic_inter_Ioi,ho]
  have he' : (∫ p in Ioc R 1, G 0 / p) = G 0 * log (1/R) := by
    simp_rw [div_eq_mul_inv]
    rw [integral_const_mul,←intervalIntegral.integral_of_le hR',integral_inv_of_pos hR zero_lt_one]
    simp
  rw [he',add_sub_cancel_right,sub_add_eq_sub_sub,sub_right_comm,sub_self,zero_sub,abs_neg]
  exact h₀.2

def leading (G : ℝ → ℝ) (k t : ℝ) : ℝ :=
  (Ioi (1:ℝ)).indicator (fun u => u^(4/3:ℝ)*G (k*u^(2/3:ℝ))) t

lemma leading_integral (hg : Function.Even G) {k : ℝ} (hk : k ≠ 0) :
    (∫ t in Ioi 0, leading G k t * weight (4/3) t) =
      (3/2:ℝ) * ∫ p in Ioi |k|, G p/p := by
  have he : (fun t => leading G k t * weight (4/3) t) =
      (Ioi (1:ℝ)).indicator (fun t => G (|k| * t^(2/3:ℝ))/t) := by
    funext t
    unfold leading
    by_cases ht : t ∈ Ioi (1:ℝ)
    · have ht' := zero_lt_one.trans (mem_Ioi.mp ht)
      have hh : G (|k| * t^(2/3:ℝ)) = G (k*t^(2/3:ℝ)) := by
        rcases le_total 0 k with h|h
        · rw [abs_of_nonneg h]
        rw [abs_of_nonpos h,neg_mul,hg _]
      rw [indicator_of_mem ht,indicator_of_mem ht,hh,weight,abs_of_pos ht',
        mul_right_comm,← Real.rpow_add ht',show (4/3:ℝ)+(-1-4/3) = -1 by norm_num,
        Real.rpow_neg_one,inv_mul_eq_div]
    rw [indicator_of_notMem ht,indicator_of_notMem ht,zero_mul]
  rw [he,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    Ioi_inter_Ioi,max_eq_left zero_le_one,
    ← integral_comp_rpow_Ioi_of_pos' (by norm_num : (0:ℝ) < 3/2) zero_le_one,Real.one_rpow]
  have hk' := abs_pos.mpr hk
  have hsub := integral_comp_mul_left_Ioi' (fun p => G p / p) (1:ℝ) hk'
  rw [mul_one,smul_eq_mul] at hsub
  rw [←hsub,←integral_const_mul,←integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun p hp => ?_
  have hp' : 0 < p := zero_lt_one.trans hp
  rw [smul_eq_mul,←Real.rpow_mul hp'.le,show (3/2:ℝ)*(2/3) = 1 by norm_num,
    Real.rpow_one,show p^(3/2:ℝ) = p^((3:ℝ)/2-1)*p by
      rw [← Real.rpow_add_one hp'.ne',sub_add_cancel]]
  field_simp

end Frequency
end Kpz.Profile
