module

public import Quench.Thermal.Contour

/-!
# From the cylinder to the thermal reading

Integrating the contour identity over the spatial displacement gives
the beta function values of the normalized cylinder, including its
mass. These are exactly the harmonics of the real-time profile.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Real
open scoped ENNReal

namespace Quench.Thermal

variable {x r : ℝ}

def intensity (x : ℝ) := sin (π*x) * mass x ^ 2

def normalized (x r θ : ℝ) := cylinder x r θ / intensity x

def sample (C : ℝ → ℝ → ℝ) (κ : ℝ) (m : ℕ) :=
  ∫ r, cos (κ*r) * coefficient (C r) m

theorem intensity_pos (hx : 0 < x) (hx' : x < 1) : 0 < intensity x :=
  mul_pos (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hx)
    (mul_lt_of_lt_one_right pi_pos hx')) (sq_pos_of_pos (mass_pos hx hx'))

theorem cylinder_abs (x r : ℝ) : cylinder x |r| = cylinder x r := by
  ext1 θ
  simp only [cylinder,cosh_abs]

theorem cylinder_nonneg (x r θ : ℝ) : 0 ≤ cylinder x r θ :=
  rpow_nonneg (mul_nonneg zero_le_two
    (sub_nonneg.mpr ((cos_le_one θ).trans (one_le_cosh r)))) _

theorem cylinder_column (hx : 0 < x) (hx' : x < 1) (hr : r ≠ 0) (m : ℕ) :
    coefficient (cylinder x r) m =
      2 * intensity x * (∫ u, decay m u * (wedge x (r,u)).toReal) := by
  rw [← cylinder_abs x r,cylinder_coefficient hx hx' (abs_pos.mpr hr),cosh_abs,
    ← integral_const_mul,← integral_indicator measurableSet_Ioi,← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  by_cases hu : |r| < u
  · rw [indicator_of_mem (mem_Ioi.mpr hu)]
    simp only [wedge,ite_eq_left hu]
    rw [ENNReal.toReal_ofReal (inside_pos hx hx' (q := (r,u)) hu).le,inside,intensity]
    have := (mass_pos hx hx').ne'
    field_simp
  · simp [wedge,indicator,hu]

theorem cylinder_sample (hx : 0 < x) (hx' : x < 1) (κ : ℝ) (m : ℕ) :
    sample (cylinder x) κ m = intensity x * value x κ m := by
  have _ := law_probability hx hx'
  let F (q : ℝ × ℝ) := decay m q.2 * cos (κ*q.1)
  have hm : Measurable F := by unfold F decay;fun_prop
  have hi : Integrable (F ∘ coordinates) ((law x).prod (law x)) := by
    refine (integrable_const (1:ℝ)).mono' (hm.comp coordinates_continuous.measurable).aestronglyMeasurable ?_
    filter_upwards [(pair_delay (law_positive x)).positive] with p hp
    simp only [Function.comp_apply,F,coordinates,norm_mul,Real.norm_of_nonneg (decay_pos _ _).le]
    refine (mul_le_of_le_one_right (decay_pos _ _).le (abs_cos_le_one _)).trans ?_
    rw [decay,exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hp.le
  obtain ⟨hf,he⟩ := wedge_expectation hx hx' hm hi
  rw [← transform_value hx hx',← pair_harmonic (law_positive x)]
  change sample (cylinder x) κ m =
    intensity x * ∫ p, F (coordinates p) ∂(law x).prod (law x)
  erw [he,integral_prod _ hf]
  rw [sample,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  have hn : ∀ᵐ r : ℝ, r ≠ 0 := by rw [ae_iff];simp
  filter_upwards [hn] with r hr
  rw [cylinder_column hx hx' hr]
  simp only [F,mul_right_comm (decay _ _) (cos _),integral_mul_const]
  ring

theorem cylinder_mass (hx : 0 < x) (hx' : x < 1) :
    (∫ r, ∫ θ, cylinder x r θ ∂circle) = intensity x := by
  have h := cylinder_sample hx hx' 0 0
  have hz := (profile_initial hx hx' 0).symm.trans (profile_origin hx hx')
  simpa [hz,sample,coefficient] using h

theorem cylinder_integrable (hx : 0 < x) (hx' : x < 1) :
    Integrable (Function.uncurry (cylinder x)) (volume.prod circle) := by
  refine (integrable_prod_iff (by apply Measurable.aestronglyMeasurable;unfold Function.uncurry cylinder;fun_prop)).mpr ⟨?_,?_⟩
  · have hn : ∀ᵐ r : ℝ, r ≠ 0 := by rw [ae_iff];simp
    filter_upwards [hn] with r hr
    change Integrable (cylinder x r) circle
    rw [← cylinder_abs x r,circle]
    exact ((cylinder_continuous x (abs_pos.mpr hr)).intervalIntegrable 0 (2*π)).1
  · simp only [Function.uncurry,Real.norm_of_nonneg (cylinder_nonneg _ _ _)]
    apply Integrable.of_integral_ne_zero
    rw [cylinder_mass hx hx']
    exact (intensity_pos hx hx').ne'

theorem normalized_integrable (hx : 0 < x) (hx' : x < 1) :
    Integrable (Function.uncurry (normalized x)) (volume.prod circle) :=
  (cylinder_integrable hx hx').div_const _

theorem normalized_sample (hx : 0 < x) (hx' : x < 1) (κ : ℝ) (m : ℕ) :
    sample (normalized x) κ m = value x κ m := by
  calc
    _ = sample (cylinder x) κ m / intensity x := by
      simp only [sample,normalized,coefficient,div_mul_eq_mul_div,integral_div,← mul_div_assoc]
    _ = _ := by rw [cylinder_sample hx hx',mul_div_cancel_left₀ _ (intensity_pos hx hx').ne']

theorem cylinder_profile (hx : 0 < x) (hx' : x < 1) (κ : ℝ) (m : ℕ) :
    sample (normalized x) κ m = harmonic (fun t => profile x (κ,t)) m :=
  (normalized_sample hx hx' _ _).trans (profile_harmonic hx hx' _ _).symm

theorem cylinder_criterion (hx : 0 < x) (hx' : x < 1) (σ : ℕ → ℝ → FiniteMeasure ℝ) :
    (∀ (k : ℕ → ℝ) (κ : ℝ), Tendsto k atTop (𝓝 κ) → ∀ m,
      Tendsto (fun i => coefficient (equilibrium (σ i (k i))) m) atTop
        (𝓝 (sample (normalized x) κ m))) ↔
      LocallyUniform (fun i y => cosine (σ i y.1) y.2) (profile x) := by
  simp only [normalized_sample hx hx']
  exact profile_criterion hx hx' σ

end Quench.Thermal
end
