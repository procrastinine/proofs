import Kpz.Profile.WaveFrequency
import Kpz.Profile.WaveLevy

/-!
# Frequency law of a colour wave

To recover the signed frequency law, dilate the charge measure by
the reciprocal three-halves power of the absolute wave number.
The characteristic function then converges from either side of
zero. Its limit determines a unique symmetric probability measure.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Kpz.Profile

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ ν : ProbabilityMeasure ℝ}

/-- The law of the signed rescaled frequency for nonzero momentum. -/
def rescaledFrequency (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    (k : ℝ) : ProbabilityMeasure ℝ :=
  (SkP hH h0 ht k).map ((|k|^(3/2:ℝ))⁻¹ * ·)

/-- A probability law with the characteristic function given by
the limiting spatial profile. -/
def FrequencyLaw (G : ℝ → ℝ) (μ : ProbabilityMeasure ℝ) : Prop :=
  ∀ t : ℝ, charFun (μ : Measure ℝ) t = frequencyResponse G t

theorem FrequencyLaw.symmetric (h : FrequencyLaw G μ) :
    (μ : Measure ℝ).map (fun y => -y) = μ :=
  Frequency.symmetric h

theorem FrequencyLaw.unique (h : FrequencyLaw G μ) (h' : FrequencyLaw G ν) :
    μ = ν := by
  apply Subtype.ext
  change (μ : Measure ℝ) = (ν : Measure ℝ)
  exact Measure.ext_of_charFun (funext fun t => (h t).trans (h' t).symm)

theorem frequency_scale :
    Tendsto (fun k : ℝ => (|k|^(1/2:ℝ))⁻¹) (𝓝[≠] 0) atTop := by
  refine tendsto_inv_nhdsGT_zero.comp (f := fun k : ℝ => |k|^(1/2:ℝ)) ?_
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have hc : Continuous (fun k : ℝ => |k|^(1/2:ℝ)) :=
      continuous_abs.rpow_const (fun _ => Or.inr (by norm_num))
    simpa [Real.zero_rpow (show (1/2:ℝ) ≠ 0 by norm_num)] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  filter_upwards [self_mem_nhdsWithin] with k hk
  exact Real.rpow_pos_of_pos (abs_pos.mpr hk) _

lemma rescaledFrequency_charFun (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    (k t : ℝ) :
    let N := (|k|^(1/2:ℝ))⁻¹
    charFun (rescaledFrequency hH h0 ht k) t = (chargeCos q (1/N^2) (t*N^3):ℂ) := by
  intro N
  have h₂ : N^2 = |k|⁻¹ := by
    unfold N
    rw [inv_pow,← Real.rpow_mul_natCast (abs_nonneg _)]
    norm_num
  have h₃ : N^3 = (|k|^(3/2:ℝ))⁻¹ := by
    unfold N
    rw [inv_pow,← Real.rpow_mul_natCast (abs_nonneg _)]
    norm_num
  have he (t : ℝ) : chargeCos q |k| t = chargeCos q k t := by
    rcases le_total 0 k with hk|hk
    · rw [abs_of_nonneg hk]
    simp [abs_of_nonpos hk,chargeCos,neg_mul]
  change charFun ((Sk q k).map _) t = _
  rw [charFun_map_mul,h₂,h₃,one_div,inv_inv,he,mul_comm _ t,chargeCos,← charFun_Sk_eq hH h0 ht]

theorem StrongLimit.frequency_characteristic (h : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (t : ℝ) :
    Tendsto (fun k => charFun (rescaledFrequency hH h0 ht k) t) (𝓝[≠] 0)
      (𝓝 (frequencyResponse G t:ℂ)) := by
  simp_rw [rescaledFrequency_charFun]
  exact (Complex.continuous_ofReal.tendsto _).comp
    ((h.frequency_tendsto hd hH h0 ht t).comp frequency_scale)

theorem StrongLimit.frequency_law (h : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) :
    ∃ μ : ProbabilityMeasure ℝ, FrequencyLaw G μ ∧
      Tendsto (rescaledFrequency hH h0 ht) (𝓝[≠] 0) (𝓝 μ) := by
  have hc : Continuous (fun t => (frequencyResponse G t:ℂ)) :=
    Complex.continuous_ofReal.comp (h.response_continuous.comp
      (continuous_abs.rpow_const (fun _ => Or.inr (by norm_num : (0:ℝ) ≤ 2/3))))
  obtain ⟨μ,hμ⟩ := Frequency.law_of_characteristic hc.continuousAt
    (h.frequency_characteristic hd hH h0 ht)
  exact ⟨μ,hμ,Frequency.tendsto_of_characteristic fun t =>
    by rw [hμ]; exact h.frequency_characteristic hd hH h0 ht t⟩

end Kpz.Profile
