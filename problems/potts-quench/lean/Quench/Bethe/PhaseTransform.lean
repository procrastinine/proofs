module

public import Quench.Bethe.StripValue
public import Quench.Bethe.PhaseCritical
public import Quench.Bethe.PoissonPair

/-!
# The Fourier transform of a bare phase derivative
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Bethe

open MeasureTheory Set Real
open scoped ComplexConjugate


open FourierTransform

variable {γ a : ℝ}

theorem integrable_even_cosine {f : ℝ → ℝ} (hf : Integrable f)
    (he : Function.Even f) (t : ℝ) :
    𝓕 (promote f) t = ↑(∫ u, f u * cos (2*π*u*t)) := by
  rw [even_cosine hf he]
  have hi : Integrable (fun u => cos (2*π*u*t)*f u) := hf.bdd_mul (by fun_prop)
    (c := 1) (.of_forall fun _ => abs_cos_le_one _)
  have hh : Function.Even (fun u => cos (2*π*u*t)*f u) := by
    intro u
    simp [he _]
  simp_rw [mul_comm (f _) _]
  rw [even_integral hi hh,two_smul,two_mul]

/-- The frequency is measured in cycles per unit rapidity. -/
def phaseDual (γ a t : ℝ) :=
  if t = 0 then 1-2*γ*a/π
  else sinh ((π*t/γ)*(π-2*γ*a)) / sinh ((π*t/γ)*π)

theorem phase_transform (hg : 0 < γ) (ha : 0 < a) (hb : 2*γ*a ≤ π) (t : ℝ) :
    𝓕 (promote (phaseDensity γ a)) t = ↑(phaseDual γ a t) := by
  rw [integrable_even_cosine (phaseDensity_integrable hg.le ha hb) (phaseDensity_even _ _)]
  by_cases ht : t = 0
  · simp [ht,phaseDual,phaseDensity_mass hg.le ha hb]
  let b := π-2*γ*a
  let r := π*t/γ
  have hr : r ≠ 0 := div_ne_zero (mul_ne_zero pi_ne_zero ht) hg.ne'
  have he (u : ℝ) : phaseDensity γ a u * cos (2*π*u*t) =
      γ/π * (Strip.wave b (2*γ*u) * cos (r*(2*γ*u))) := by
    rw [phase_wave hg,show r*(2*γ*u) = 2*π*u*t by unfold r; field_simp]
    exact mul_assoc _ _ _
  simp_rw [he]
  rw [integral_const_mul,Measure.integral_comp_mul_left
    (fun x => Strip.wave b x * cos (r*x)) (2*γ),abs_of_pos (by positivity),smul_eq_mul]
  change (↑(γ/π*((2*γ)⁻¹ * Strip.W r b)) : ℂ) = _
  rw [Strip.W_value (strip_angle hg ha hb) hr,phaseDual,ite_eq_right ht]
  congr 1
  unfold r
  field_simp

private theorem sinh_ratio {s t : ℝ} (ht : 0 < t) (hst : s ≤ t) :
    sinh s / sinh t ≤ exp (s-t) := by
  have hh : exp (-s) ≥ exp (s + -(t+t)) := exp_le_exp.mpr (by linarith)
  rw [div_le_iff₀ (sinh_pos_iff.mpr ht),sinh_eq,sinh_eq,mul_div_assoc',mul_sub,
    ← exp_add,← exp_add,show s-t+t = s by ring,show s-t+ -t = s+ -(t+t) by ring]
  linarith

theorem phaseDual_nonneg_le (hg : 0 < γ) (ha : 0 < a) (hb : 2*γ*a ≤ π) (t : ℝ) :
    0 ≤ phaseDual γ a t ∧ phaseDual γ a t ≤ exponentialDual a t := by
  by_cases ht : t = 0
  · simp only [phaseDual,ht,ite_true,exponentialDual,abs_zero,mul_zero,exp_zero]
    exact ⟨sub_nonneg.mpr ((div_le_one pi_pos).mpr hb),sub_le_self _ (by positivity)⟩
  let r := π*|t|/γ
  have hr : 0 < r := div_pos (mul_pos pi_pos (abs_pos.mpr ht)) hg
  have he : phaseDual γ a t = sinh (r*(π-2*γ*a)) / sinh (r*π) := by
    rw [phaseDual,ite_eq_right ht]
    rcases le_total 0 t with h|h
    · simp [r,abs_of_nonneg h]
    · simp [r,abs_of_nonpos h,neg_div,div_neg]
  rw [he]
  have hs := mul_nonneg hr.le (sub_nonneg.mpr hb)
  have hp := mul_pos hr pi_pos
  refine ⟨div_nonneg (sinh_nonneg_iff.mpr hs) (sinh_pos_iff.mpr hp).le,
    (sinh_ratio hp (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hr.le)).trans_eq ?_⟩
  unfold exponentialDual r
  congr 1
  field_simp
  ring

theorem phase_pair (hg : 0 < γ) (ha : 0 < a) (hb : 2*γ*a ≤ π) :
    RealPair (phaseDensity γ a) (phaseDual γ a) := by
  refine ⟨phaseDensity_integrable hg.le ha hb,(phaseDensity_diff hg.le ha hb).continuous,
    ?_,phase_transform hg ha hb⟩
  have hm : Measurable (phaseDual γ a) := by
    unfold phaseDual
    exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
  exact (exponentialDual_integrable ha).mono' hm.aestronglyMeasurable (.of_forall fun t => by
    have h := phaseDual_nonneg_le hg ha hb t
    rw [norm_of_nonneg h.1]
    exact h.2)

end Quench.Bethe
end
