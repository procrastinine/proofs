import Kpz.Profile.ScatterGaugeIntegrable

/-!
# Computing the first moment on the original marks

A change of variables moves the shear off the density and onto the
squared width. The quotient then has an integrable envelope on the
fixed transition region of the cutoff.
-/
noncomputable section
open Set Filter Topology Real MeasureTheory
open scoped ContDiff
namespace Kpz.Profile.Gauge
open Scatter Scatter.Cell

variable {d : ℕ} [NeZero d] {C : Cutoff} {ε r s v : ℝ}

namespace Shear

variable {h B : ℝ} {p : Place}

def baseWeight (C : Cutoff) (d : ℕ) (p : Place) := p.1^2*shape C d p.1 p.2

lemma base_measurable (C : Cutoff) (d : ℕ) [NeZero d] :
    Measurable (baseWeight C d) := (measurable_fst.pow_const _).mul (shape_measurable C d)

lemma base_core (h : baseWeight C d p ≠ 0) : p ∈ core :=
  support (right_ne_zero_of_mul h)

lemma base_bound (C : Cutoff) (d : ℕ) [NeZero d] :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (p : Place) (a : ℝ), (p ∈ core → |a| ≤ 48*(1+|p.2|)^3) →
      ‖baseWeight C d p*a‖ ≤ slabTail B p := by
  obtain ⟨U,hU,hu⟩ := unit_envelope C d
  refine ⟨4*U*48,by positivity,?_⟩
  intro p a ha
  by_cases hz : baseWeight C d p = 0
  · rw [hz,zero_mul,norm_zero,slabTail]
    exact mul_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _) (tail_pos _).le
  have hp := base_core hz
  have h₁ := core_zone hp
  have h₂ : p.1^2 ≤ 4 := by nlinarith [show 1 ≤ p.1 from hp.1,show p.1 ≤ 2 from hp.2]
  rw [Real.norm_eq_abs,abs_mul,baseWeight,abs_mul,abs_of_nonneg (sq_nonneg _),slabTail,
    Set.indicator_of_mem (show p.1 ∈ Icc (1/4:ℝ) 4 from h₁)]
  refine (mul_le_mul (mul_le_mul h₂ (hu p) (abs_nonneg _) (by norm_num))
    (ha hp) (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold tail
  field_simp

lemma base_integrable (C : Cutoff) (d : ℕ) [NeZero d] :
    Integrable (baseWeight C d) ∧ Integrable (fun p => baseWeight C d p*p.2) := by
  obtain ⟨B,hB,h⟩ := base_bound C d
  have hi := slab_integrable B
  refine ⟨hi.mono' (base_measurable C d).aestronglyMeasurable (.of_forall fun p => ?_),
    hi.mono' ((base_measurable C d).mul measurable_snd).aestronglyMeasurable
      (.of_forall fun p => ?_)⟩
  · simpa only [mul_one] using h p 1 fun _ => by
      rw [abs_one]
      linarith [one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg p.2) : 1 ≤ 1+|p.2|) (n := 3)]
  · exact h p p.2 fun _ => by
      have h₁ : 1+|p.2| ≤ (1+|p.2|)^3 := by
        simpa using pow_le_pow_right₀ (show 1 ≤ 1+|p.2| by simp) (by decide : 1 ≤ 3)
      linarith [abs_nonneg p.2]

lemma base_moment (C : Cutoff) (d : ℕ) [NeZero d] :
    (∫ p in upper, baseWeight C d p*p.2) = 6/d := by
  have he : (∫ p in upper, baseWeight C d p*p.2) =
      (∫ p, baseWeight C d p*p.2) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    rw [show baseWeight C d p = 0 by
      by_contra hn
      exact hp (core_upper (base_core hn)),zero_mul]
  rw [he]
  change (∫ p, baseWeight C d p*p.2 ∂volume.prod volume) = _
  rw [integral_prod _ (base_integrable C d).2,←tilt_width C d]
  have hz (r v : ℝ) : baseWeight C d (r,v)*v = r^2*v*shape C d r v := by
    simp only [baseWeight]
    ring
  simp_rw [hz]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro r hr
  have h (v : ℝ) : shape C d r v = 0 := by
    by_contra hn
    have hm := support (p := (r,v)) hn
    exact hr ⟨by linarith [show 1 ≤ r from hm.1],by linarith [show r ≤ 2 from hm.2]⟩
  simp [h]

def moment (C : Cutoff) (d : ℕ) (ε s : ℝ) :=
  ∫ p in upper, p.1^2*residual C d ε s p

lemma moment_origin (he : 0 < ε) (hε : ε ≤ 1/128) (hs : |s| ≤ 1)
    (C : Cutoff) (d : ℕ) [NeZero d] :
    moment C d ε s = (∫ p in upper, baseWeight C d p*incoming ε s p) := by
  let f := fun p : Place => p.1^2*transported C d ε s p
  let g := fun p : Place => baseWeight C d p
  let j := fun p : Place => g p * ((retained ε).indicator (fun q => (den (s*ε) q^2)⁻¹) p)
  have h₁ : IntegrableOn g upper := (base_integrable C d).1.integrableOn
  have hf : IntegrableOn f upper := by
    refine (((weighted_residual he hε hs C d).const_mul ε).add h₁).congr ?_
    filter_upwards with p
    simp only [f,g,residual,baseWeight,Pi.add_apply]
    field_simp
    ring
  have hj : IntegrableOn j upper := by
    obtain ⟨B,hB,h⟩ := base_bound C d
    have hm : Measurable j := (base_measurable C d).mul
      (Measurable.indicator (by unfold den;fun_prop)
        (show MeasurableSet (retained ε) from measurableSet_le (by fun_prop) measurable_const))
    refine (slab_integrable B).integrableOn.mono' hm.aestronglyMeasurable
      (.of_forall fun p => h _ _ fun hp => ?_)
    have hc : 1 ≤ (1+|p.2|)^3 := one_le_pow₀ (by simp)
    by_cases hr : p ∈ retained ε
    · have hd := (scale_bound he hs hp (by linarith : ε ≤ 1/32) le_rfl hr).1
      rw [Set.indicator_of_mem hr,abs_of_nonneg (by positivity : 0 ≤ (den (s*ε) p^2)⁻¹)]
      have hh := inv_anti₀ (by norm_num : (0:ℝ) < (1/2)^2)
        (pow_le_pow_left₀ (by norm_num) hd 2)
      linarith
    rw [Set.indicator_of_notMem hr,abs_zero]
    positivity
  have heq : (∫ p in upper, f p) = ∫ p in upper, j p := by
    rw [substitute (s*ε) f]
    refine setIntegral_congr_fun measurable_upper fun p hp => ?_
    have hd := den_pos (s*ε) hp
    simp only [f,transported,neg_mul,undo _ hp,den_move _ hp]
    change (p.1/den (s*ε) p)^2 * _ / den (s*ε) p^2 = _
    unfold j g baseWeight source
    by_cases hr : p ∈ retained ε
    · simp only [Set.indicator_of_mem hr]
      field_simp
    simp only [Set.indicator_of_notMem hr,zero_div,mul_zero]
  have hx (p) : p.1^2*residual C d ε s p = (f p-g p)/ε := by
    simp only [residual,f,g,baseWeight]
    ring
  have hy (p) : baseWeight C d p*incoming ε s p = (j p-g p)/ε := by
    simp only [incoming,j,g]
    ring
  unfold moment
  simp_rw [hx,hy]
  rw [integral_div,integral_div,integral_sub hf h₁,integral_sub hj h₁,heq]

end Shear
end Kpz.Profile.Gauge
