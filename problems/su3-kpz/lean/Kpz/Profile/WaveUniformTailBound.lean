module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Integrating the projection tail

A probability bound K/u for the length above u becomes K/t² for
its square root. Splitting the tail integral at the square root of
K gives a half moment at most twice that square root.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory
open scoped ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
  {K : ℝ} {f : Ξ → ℝ}

private lemma tail_integral (hk : 0 < K) :
    (∫⁻ t : ℝ in Ioi (√K), ENNReal.ofReal (K/t^2)) = ENNReal.ofReal (√K) := by
  have hp := Real.sqrt_pos.mpr hk
  have hc : (fun t : ℝ => K/t^2) = (fun t : ℝ => K*t^(-2:ℝ)) := by
    funext t
    rw [show (-2:ℝ) = ((-2:ℤ):ℝ) by norm_num,Real.rpow_intCast,zpow_neg]
    norm_num [div_eq_mul_inv]
  simp_rw [show ∀ t : ℝ, K/t^2 = K*t^(-2:ℝ) from congr_fun hc]
  have hi := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hp).const_mul K
  have hs : 0 ≤ᵐ[volume.restrict (Ioi (√K))] (fun t : ℝ => K*t^(-2:ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := hp.trans ht
    change 0 ≤ K*t^(-2:ℝ)
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hi hs, integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num) hp,
    show (-2:ℝ)+1 = -1 by norm_num,Real.rpow_neg_one,neg_div_neg_eq,div_one,
    ← div_eq_mul_inv,div_eq_iff hp.ne' |>.mpr (Real.mul_self_sqrt hk.le).symm]

lemma sqrt_tail (hm : Measurable f) (hk : 1 ≤ K)
    (h : ∀ t : ℝ, 1 ≤ t → ν {ξ | t < f ξ} ≤ ENNReal.ofReal (K/t)) :
    Integrable (fun ξ => √(f ξ)) ν ∧ (∫ ξ, √(f ξ) ∂ν) ≤ 2*√K := by
  have hp : 0 < K := zero_lt_one.trans_le hk
  have ht := Real.sqrt_pos.mpr hp
  have hn : 0 ≤ᵐ[ν] (fun ξ => √(f ξ)) := .of_forall fun _ => Real.sqrt_nonneg _
  have hh : (∫⁻ ξ, ENNReal.ofReal (√(f ξ)) ∂ν) ≤ ENNReal.ofReal (2*√K) := by
    rw [lintegral_eq_lintegral_meas_lt ν hn hm.sqrt.aemeasurable,← Ioc_union_Ioi_eq_Ioi ht.le,
      two_mul,ENNReal.ofReal_add ht.le ht.le]
    refine (lintegral_union_le _ _ _).trans (add_le_add ?_ ?_)
    · have hu : ∀ t ∈ Ioc (0:ℝ) (√K), ν {ξ | t < √(f ξ)} ≤ 1 :=
        fun _ _ => prob_le_one
      simpa only [setLIntegral_const,one_mul,Real.volume_Ioc,sub_zero] using
        setLIntegral_mono' (μ := volume) measurableSet_Ioc hu
    rw [← tail_integral hp]
    apply setLIntegral_mono' measurableSet_Ioi
    intro t h₀
    have h₁ : 0 < t := ht.trans h₀
    have h₂ : 1 ≤ t^2 := hk.trans ((Real.sqrt_le_iff).mp (mem_Ioi.mp h₀).le).2
    have he : {ξ | t < √(f ξ)} = {ξ | t^2 < f ξ} :=
      Set.ext fun ξ => Real.lt_sqrt h₁.le
    rw [he]
    exact h _ h₂
  refine ⟨⟨hm.sqrt.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).mpr
    (lt_of_le_of_lt hh ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hm.sqrt.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end Kpz.Profile.UniformColour.Certificate.Angular
