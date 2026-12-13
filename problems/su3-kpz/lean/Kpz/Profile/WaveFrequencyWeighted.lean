import Kpz.Profile.WaveFrequencyPower

/-!
# Interpolation between two powers in a moment integral

When one estimate grows too fast at infinity and the other gives
insufficient decay at the origin, shifting both exponents by the
smaller one reduces the comparison to a bounded function.
-/

noncomputable section
open Real Filter Set MeasureTheory
namespace Kpz.Profile.Frequency

open Kpz.Transport

theorem weighted_between {f : ℝ → ℝ} (hf : Measurable f) {A B p a b h : ℝ}
    (hh : 0 < h) (hb : b < p) (ha : p < a)
    (hs : ∀ t, 0 < t → |f t| ≤ A*h*t^a) (hl : ∀ t, 0 < t → |f t| ≤ B*t^b) :
    IntegrableOn (fun t => f t * weight p t) (Ioi 0) ∧
    |∫ t in Ioi 0, f t * weight p t| ≤
      (A / (a-p) + B / (p-b)) * h^((p-b)/(a-b)) := by
  let g := fun t : ℝ => f t / t^b
  have hg : Measurable g := by unfold g; fun_prop
  have h₀ (t : ℝ) (ht : 0 < t) : |g t| ≤ A*h*t^(a-b) := by
    unfold g
    rw [abs_div,abs_of_pos (by positivity : 0 < t^b),
      Real.rpow_sub ht,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hs t ht) (by positivity)
  have h₁ (t : ℝ) (ht : 0 < t) : |g t| ≤ B := by
    unfold g
    rw [abs_div,abs_of_pos (by positivity : 0 < t^b),div_le_iff₀ (by positivity)]
    exact hl t ht
  have he : (fun t => f t * weight p t) =ᵐ[volume.restrict (Ioi 0)]
      fun t => g t * weight (p-b) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    unfold g weight
    rw [abs_of_pos ht',show -1-(p-b) = (-1-p)+b by ring,Real.rpow_add ht']
    field_simp
  obtain ⟨hi,hm⟩ := weighted_rate hg hh (sub_pos.mpr hb) (by linarith : p-b < a-b)
    h₀ h₁
  refine ⟨hi.congr he.symm,?_⟩
  rw [integral_congr_ae he]
  simpa only [sub_sub_sub_cancel_right] using hm

end Kpz.Profile.Frequency
