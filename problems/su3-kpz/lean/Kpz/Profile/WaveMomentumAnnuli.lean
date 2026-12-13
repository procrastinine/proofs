module

public import Kpz.Profile.WaveMomentumGreenLaw

/-!
# Combining errors near zero momentum

The cut measure is infinite at zero momentum. Separate bounds on annuli
therefore need to be summed before they can control a bounded interval.
Any positive power of the radius suffices. Constants and exponents can
depend on the upper radius of the interval.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Clock.Data

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω} {M K : ℝ}

def annulus (D : Cut Ω) (K : ℝ) := {y | |D.p 0 y| ∈ Ioc (K/2) K}

private lemma dyadic_union (hz : ∀ᵐ y ∂D.ν, D.p 0 y ≠ 0) (hm : 0 < M) :
    {y | |D.p 0 y| ≤ M} =ᵐ[D.ν] ⋃ n : ℕ, annulus D (M*(1/2)^n) := by
  filter_upwards [hz] with y hy
  simp only [Set.mem_iUnion, annulus, mem_ofPred_eq,mem_Ioc]
  constructor
  · intro hu
    have h₁ := div_pos (abs_pos.mpr hy) hm
    obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near_of_lt_one h₁ ((div_le_one hm).mpr hu)
      (by norm_num : 0 < (1/2:ℝ)) (by norm_num)
    rw [pow_succ,lt_div_iff₀ hm] at hn
    rw [div_le_iff₀ hm] at hn'
    exact ⟨n,by constructor <;> linarith⟩
  rintro ⟨n,_,hn⟩
  exact hn.trans (mul_le_of_le_one_right hm.le
    (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)))

private lemma annular_integral {f : Ω → ℝ} {A b : ℝ}
    (hz : ∀ᵐ y ∂D.ν, D.p 0 y ≠ 0) (hm : 0 < M)
    (hf : AEStronglyMeasurable f D.ν) (ha : 0 ≤ A) (hb : 0 < b)
    (hc : ∀ K ∈ Ioc (0:ℝ) M, IntegrableOn f (annulus D K) D.ν ∧
      (∫ y in annulus D K, |f y| ∂D.ν) ≤ A*K^b) :
    IntegrableOn f {y | |D.p 0 y| ≤ M} D.ν ∧
      (∫ y in {y | |D.p 0 y| ≤ M}, |f y| ∂D.ν) ≤
        A*M^b*(1-(1/2:ℝ)^b)⁻¹ := by
  let z := (1/2:ℝ)^b
  have hz₀ : 0 ≤ z := by unfold z; positivity
  have hz₁ : z < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hb
  let E (n : ℕ) := annulus D (M*(1/2)^n)
  let s := {y | |D.p 0 y| ≤ M}
  have ht : (∫⁻ y in s, ‖f y‖ₑ ∂D.ν) ≤ ENNReal.ofReal (A*M^b*(1-z)⁻¹) := by
    rw [Measure.restrict_congr_set (dyadic_union hz hm),← tsum_geometric_of_lt_one hz₀ hz₁,
      ← tsum_mul_left,ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
        ((summable_geometric_of_lt_one hz₀ hz₁).mul_left _)]
    refine (lintegral_iUnion_le E _).trans (tsum_le_tsum fun n => ?_)
    have hn : M*(1/2)^n ∈ Ioc (0:ℝ) M := ⟨by positivity,mul_le_of_le_one_right hm.le
      (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))⟩
    obtain ⟨hi,hq⟩ := hc _ hn
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hi]
    apply ENNReal.ofReal_le_ofReal
    simp only [Real.norm_eq_abs]
    refine hq.trans_eq ?_
    rw [Real.mul_rpow hm.le (by positivity), ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2),
      mul_comm (n:ℝ), Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2),mul_assoc]
  have hi : IntegrableOn f s D.ν := ⟨hf.restrict,ht.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hi,?_⟩
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hi] at ht
  simp only [Real.norm_eq_abs] at ht
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (inv_nonneg.mpr (sub_nonneg.mpr hz₁.le)))).mp ht

/-- Powers may be chosen separately for the smoothing scale and for
the radius of each momentum annulus. -/
def Annular (D : Cut Ω) (f : ℝ → Ω → ℝ) : Prop :=
  (∀ᶠ e in 𝓝[>] (0:ℝ), AEStronglyMeasurable (f e) D.ν) ∧
  ∀ M : ℝ, 1 ≤ M → ∃ A a b : ℝ, 0 ≤ A ∧ 0 < a ∧ 0 < b ∧
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ K ∈ Ioc (0:ℝ) M,
      IntegrableOn (f e) (annulus D K) D.ν ∧
      (∫ y in annulus D K, |f e y| ∂D.ν) ≤ A*e^a*K^b

theorem Annular.localError {f : ℝ → Ω → ℝ} (h : Annular D f)
    (hp : Measurable (D.p 0)) (hz : ∀ᵐ y ∂D.ν, D.p 0 y ≠ 0) : LocalError D f := by
  intro M hm δ hδ
  have hm' := zero_lt_one.trans_le hm
  let s := {y | |D.p 0 y| ≤ M}
  have hs : MeasurableSet s := measurableSet_le (continuous_abs.measurable.comp hp) measurable_const
  obtain ⟨A,a,b,ha,ha',hb,hh⟩ := h.2 M hm
  have ht : Tendsto (fun e : ℝ => A*e^a*M^b*(1-(1/2:ℝ)^b)⁻¹) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun e : ℝ => A*e^a*M^b*(1-(1/2:ℝ)^b)⁻¹) := by fun_prop
    simpa [Real.zero_rpow ha'.ne'] using hc.continuousWithinAt
      (s := Ioi 0) (x := 0) |>.tendsto
  filter_upwards [h.1,hh,self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hδ)] with e he hh' he' hδ'
  have he₀ : 0 < e := he'
  obtain ⟨hi,hb'⟩ := annular_integral hz hm' he (show 0 ≤ A*e^a by positivity) hb hh'
  refine ⟨s.indicator (fun y => |f e y|),(integrable_indicator_iff hs).mpr hi.abs,?_,?_,?_⟩
  · intro y
    exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
  · intro y hy
    rw [Set.indicator_of_mem (show y ∈ s from hy)]
    exact le_abs_self _
  rw [integral_indicator hs]
  exact hb'.trans_lt hδ'

end Kpz.Profile.UniformColour.Certificate.Clock.Data
