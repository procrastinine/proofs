module

public import Quench.Response.Mellin

/-!
# The spatial Fourier transform in Laplace time

In the forward cone the two null distances are positive. A Laplace weight in time
and a Fourier wave in space split into two conjugate factors on this quadrant.
Their integrals determine the full momentum dependence.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology Complex
open scoped ComplexConjugate ENNReal

namespace Quench

theorem nullCoordinates_det : |nullCoordinates.toLinearMap.det| = 2 := by
  let L := nullCoordinates.toLinearMap
  have hs : L.comp L = (2 : ℝ) • (LinearMap.id : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
    apply LinearMap.ext
    intro p
    change (p.1+p.2+(p.1-p.2), p.1+p.2-(p.1-p.2)) = (2 : ℝ) • p
    ext <;> simp <;> ring
  have h := congrArg LinearMap.det hs
  rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, Module.finrank_prod,
    Module.finrank_self, mul_one] at h
  change |L.det| = 2
  rw [← sq_eq_sq₀ (abs_nonneg _) (by norm_num), sq_abs, sq, h]

/-- The Jacobian includes the factor one half when we change to the two null
distances. This version works for any two integrable functions. -/
theorem null_integral {F : ℝ × ℝ → ℂ} {f g : ℝ → ℂ} {c : ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume)
    (h : ∀ T X, F (T,X) = c * (f (T+X) * g (T-X))) :
    Integrable F volume ∧ (∫ p, F p) = c / 2 * ((∫ t, f t) * ∫ t, g t) := by
  let L := nullCoordinates.toLinearMap
  let G := fun p : ℝ × ℝ => c * (f p.1 * g p.2)
  have mL : Measurable L := L.continuous_of_finiteDimensional.measurable
  have e : F = G ∘ L := funext fun p => h p.1 p.2
  have hdet : L.det ≠ 0 := by
    intro h
    have hd : |L.det| = 2 := nullCoordinates_det
    simp [h] at hd
  have hmap : (volume : Measure (ℝ × ℝ)).map L =
      ENNReal.ofReal ((2 : ℝ)⁻¹) • volume := by
    rw [Measure.volume_eq_prod, Measure.map_linearMap_addHaar_eq_smul_addHaar _ hdet, abs_inv]
    exact congrArg (fun u : ℝ => ENNReal.ofReal (u⁻¹) • (volume.prod volume)) nullCoordinates_det
  have hi : Integrable G volume := (hf.mul_prod hg).const_mul c
  have hj : Integrable G (volume.map L) := hmap ▸ hi.smul_measure ENNReal.ofReal_ne_top
  rw [e]
  refine ⟨hj.comp_measurable mL, ?_⟩
  rw [show (∫ p, (G ∘ L) p) = ∫ p, G p ∂(volume.map L) from
    (integral_map mL.aemeasurable hj.aestronglyMeasurable).symm, hmap,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), real_smul,
    Measure.volume_eq_prod, ofReal_inv]
  unfold G
  rw [integral_const_mul, integral_prod_mul]
  push_cast
  ring

def spatialRate (x κ T : ℝ) := ∫ X, wave (-κ) X * (commutator x X T : ℂ)

def dampedRate (x κ r : ℝ) (p : ℝ × ℝ) : ℂ :=
  if 0 < p.1 then (decay r p.1 : ℂ) * (wave (-κ) p.2 * (commutator x p.2 p.1 : ℂ))
  else 0

def rayFactor (x : ℝ) (z : ℂ) :=
  (Ioi (0:ℝ)).indicator (fun u => exp (-z * u) * ↑(u ^ (-x)))

def rayParameter (r κ : ℝ) := ((r : ℂ) + κ * I) / 2

theorem rayParameter_re (r κ : ℝ) : (rayParameter r κ).re = r / 2 := by simp [rayParameter]

theorem rayParameter_sq (r κ : ℝ) : ‖rayParameter r κ‖ ^ 2 = (r ^ 2 + κ ^ 2) / 4 := by
  rw [Complex.sq_norm, normSq_apply, rayParameter_re]
  simp [rayParameter]
  ring

variable {x κ r : ℝ}

theorem rayFactor_integrable (hx' : x < 1) {z : ℂ} (hz : 0 < z.re) :
    Integrable (rayFactor x z) volume := by
  apply (integrable_indicator_iff measurableSet_Ioi).mpr
  simpa only [show 1-x-1 = -x by ring] using power_complex_integrable (sub_pos.mpr hx') hz

theorem rayFactor_integral (hx' : x < 1) {z : ℂ} (hz : 0 < z.re) :
    ∫ u, rayFactor x z u = z ^ (↑(x-1) : ℂ) * ↑(Real.Gamma (1-x)) := by
  rw [rayFactor, integral_indicator measurableSet_Ioi]
  simpa only [show 1-x-1 = -x by ring, show -(1-x) = x-1 by ring] using
    power_complex_integral (sub_pos.mpr hx') hz

theorem dampedRate_factor (x κ r T X : ℝ) :
    dampedRate x κ r (T,X) = (2 * ↑(Real.sin (Real.pi*x))) *
      (rayFactor x (rayParameter r κ) (T+X) * conj (rayFactor x (rayParameter r κ) (T-X))) := by
  by_cases h : |X| < T
  · have hT : 0 < T := (abs_nonneg _).trans_lt h
    have hp : 0 < T+X := by linarith [(abs_lt.mp h).1]
    have hm : 0 < T-X := by linarith [(abs_lt.mp h).2]
    have he : (decay r T : ℂ) * wave (-κ) X =
        exp (-(rayParameter r κ) * ↑(T+X)) * conj (exp (-(rayParameter r κ) * ↑(T-X))) := by
      unfold decay wave rayParameter
      rw [ofReal_exp, ← exp_conj, ← Complex.exp_add, ← Complex.exp_add]
      simp only [map_mul, map_neg, map_div₀, map_ofNat, map_add, conj_ofReal, conj_I]
      push_cast
      congr 1
      ring
    simp only [dampedRate, ite_eq_left hT, commutator, abs_of_pos hT, ite_eq_left h, one_mul,
      rayFactor, indicator_of_mem (mem_Ioi.mpr hp), indicator_of_mem (mem_Ioi.mpr hm),
      map_mul, conj_ofReal]
    rw [show T ^ 2-X ^ 2 = (T+X)*(T-X) by ring, Real.mul_rpow hp.le hm.le,
      ← mul_assoc, he]
    push_cast
    ring
  have hz : dampedRate x κ r (T,X) = 0 := by
    unfold dampedRate
    dsimp only
    split
    · next ht =>
        rw [commutator, abs_of_pos ht, ite_eq_right h, ofReal_zero, mul_zero, mul_zero]
    · rfl
  rw [hz]
  by_cases hp : 0 < T+X
  · have hm : ¬ 0 < T-X := fun hm => h (abs_lt.mpr ⟨by linarith, by linarith⟩)
    simp [rayFactor, hm]
  · simp [rayFactor, hp]

theorem integrable_conj {f : ℝ → ℂ} (hf : Integrable f volume) :
    Integrable (fun y => conj (f y)) volume :=
  hf.norm.mono' (continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (ae_of_all _ fun _ => (norm_conj _).le)

theorem dampedRate_integrable (hx' : x < 1) (hr : 0 < r) (κ : ℝ) :
    Integrable (dampedRate x κ r) volume := by
  have hi := rayFactor_integrable hx' (z := rayParameter r κ)
    (by rw [rayParameter_re]; exact half_pos hr)
  exact (null_integral hi (integrable_conj hi) (dampedRate_factor x κ r)).1

theorem spatialRate_measurable (x κ : ℝ) : Measurable (spatialRate x κ) := by
  have hw : Measurable (fun p : ℝ × ℝ => wave (-κ) p.2) := by unfold wave; fun_prop
  have hm := hw.mul (continuous_ofReal.measurable.comp (commutator_measurable x))
  exact (StronglyMeasurable.integral_prod_right
    (f := fun t X => wave (-κ) X * (commutator x X t : ℂ)) hm.stronglyMeasurable).measurable

theorem dampedRate_integral_right (x κ r : ℝ) :
    (fun T => ∫ X, dampedRate x κ r (T,X)) =
      (Ioi 0).indicator (fun T => (decay r T : ℂ) * spatialRate x κ T) := by
  funext T
  by_cases h : 0 < T
  · simp only [dampedRate, ite_eq_left h, indicator_of_mem (mem_Ioi.mpr h),
      integral_const_mul, spatialRate]
  · simp [dampedRate, h]

theorem spatialRate_order (hx' : x < 1) (κ : ℝ) : ExponentialOrder (spatialRate x κ) := by
  intro r hr
  rw [← integrable_indicator_iff measurableSet_Ioi, ← dampedRate_integral_right]
  exact Integrable.integral_prod_left (dampedRate_integrable hx' hr κ)

theorem rayFactor_sq (hx' : x < 1) (hr : 0 < r) (κ : ℝ) :
    ‖∫ u, rayFactor x (rayParameter r κ) u‖ ^ 2 =
      (r^2+κ^2) ^ (x-1) * 4 ^ (1-x) * Real.Gamma (1-x) ^ 2 := by
  have hz : 0 < (rayParameter r κ).re := by rw [rayParameter_re]; exact half_pos hr
  rw [rayFactor_integral hx' hz, norm_mul, norm_cpow_real,
    Complex.norm_of_nonneg (Real.Gamma_pos_of_pos (sub_pos.mpr hx')).le, mul_pow]
  have h (y : ℝ) (hy : 0 ≤ y) : (y ^ (x-1)) ^ 2 = (y ^ 2) ^ (x-1) := by
    rw [← Real.rpow_two (y ^ (x-1)), ← Real.rpow_mul hy, mul_comm,
      Real.rpow_mul hy, Real.rpow_two]
  rw [h _ (norm_nonneg _), rayParameter_sq, Real.div_rpow (by positivity) (by norm_num),
    show 1-x = -(x-1) by ring, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4), div_eq_mul_inv]

theorem amplitude_match (hx : 0 < x) (hx' : x < 1) :
    Real.sin (Real.pi*x) * 4 ^ (1-x) * Real.Gamma (1-x) ^ 2 =
      spectralAmplitude x * Real.Gamma x * Real.Gamma (1-x) := by
  have hG := Real.Gamma_pos_of_pos hx
  have hp := Real.pi_pos
  have hs := Real.sin_pos_of_pos_of_lt_pi (mul_pos hp hx) (by nlinarith : Real.pi*x < Real.pi)
  have h : Real.pi = Real.Gamma x * Real.Gamma (1-x) * Real.sin (Real.pi*x) := by
    rw [Real.Gamma_mul_Gamma_one_sub, div_mul_cancel₀ _ hs.ne']
  unfold spectralAmplitude
  calc
    _ = Real.Gamma x * Real.Gamma (1-x) * Real.sin (Real.pi*x) * 4 ^ (1-x) /
        Real.Gamma x ^ 2 * Real.Gamma x * Real.Gamma (1-x) := by field_simp
    _ = _ := by rw [← h]

/-- The factor in front of the Stieltjes integral is the spectral amplitude,
including the Jacobian of the two null coordinates. -/
theorem spatialRate_laplace (hx : 0 < x) (hx' : x < 1) (hr : 0 < r) (κ : ℝ) :
    timeLaplace (spatialRate x κ) r =
      ↑(spectralAmplitude x * Real.Gamma x * Real.Gamma (1-x) * (r^2+κ^2) ^ (x-1)) := by
  have hi := rayFactor_integrable hx' (z := rayParameter r κ)
    (by rw [rayParameter_re]; exact half_pos hr)
  have hj := (null_integral hi (integrable_conj hi) (dampedRate_factor x κ r)).2
  rw [timeLaplace, ← integral_indicator measurableSet_Ioi, ← dampedRate_integral_right,
    ← integral_prod (dampedRate x κ r) (dampedRate_integrable hx' hr κ)]
  change (∫ p, dampedRate x κ r p) = _
  rw [hj, integral_conj, mul_conj', ← ofReal_pow, rayFactor_sq hx' hr,
    ← amplitude_match hx hx']
  push_cast
  ring

end Quench
end
