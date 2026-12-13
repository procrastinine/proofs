module

public import Kpz.Profile.WaveStepTest

/-!
# The central jump of a sine integral

Plancherel for a unit interval gives the integral of
(1 − cos p) / p² on the positive half-line. An integration by parts
then computes the conditionally convergent integral of sin p / p.
-/

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory FourierTransform SchwartzMap
open scoped Topology ENNReal ContDiff

namespace Kpz.Profile.Step

def sincSquare (p : ℝ) : ℝ := (1-cos p) / p^2

lemma sincSquare_pos (p : ℝ) : 0 ≤ sincSquare p :=
  div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _)

lemma sincSquare_transform {ξ : ℝ} (h : ξ ≠ 0) :
    ‖𝓕⁻ (fun x => (segment 1 x : ℂ)) ξ‖^2 = 2 * sincSquare (angular ξ) := by
  rw [segment_transform h,mul_one,norm_div,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,div_pow,sq_abs,Complex.sq_norm,Complex.normSq_sub,
    ← Complex.sq_norm,Complex.norm_exp_ofReal_mul_I,Complex.normSq_one,map_one,mul_one,
    Complex.exp_ofReal_mul_I_re,sincSquare]
  ring

private lemma unit_energy (u : Signal) (hu : ⇑u =ᵐ[volume] fun x => (segment 1 x : ℂ)) :
    ‖u‖^2 = 1 := by
  rw [norm_square_of_ae hu]
  have h (x : ℝ) : ‖(segment 1 x : ℂ)‖^2 = ‖segment 1 x‖ := by
    rw [segment_nonneg zero_le_one,Complex.norm_real]
    by_cases hx : x ∈ Ico (0:ℝ) 1 <;> simp [hx]
  simp_rw [h,segment_integral,abs_one]

private theorem unit_plancherel :
    Integrable (fun x => 2 * sincSquare (angular x)) ∧
    (∫ x, 2 * sincSquare (angular x)) = 1 := by
  let f : ℝ → ℂ := fun x => (segment 1 x : ℂ)
  have hf : Integrable f := (segment_integrable 1).ofReal
  have h₂ : MemLp f 2 := by
    simpa using (segment_memLp 1 2).ofReal (K := ℂ)
  let u := h₂.toLp f
  have hu := unit_energy u h₂.coeFn_toLp
  have he : (fun x => ‖(𝓕⁻ u : Signal) x‖^2) =ᵐ[volume] fun x => 2 * sincSquare (angular x) := by
    filter_upwards [inverse_transform hf h₂,show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff]] with x hx hz
    change (𝓕⁻ u : Signal) x = 𝓕⁻ f x at hx
    rw [hx]
    exact sincSquare_transform hz
  refine ⟨(square_integrable (𝓕⁻ u)).congr he,?_⟩
  rw [← integral_congr_ae he,← norm_square,← Lp.norm_fourier_eq (𝓕⁻ u),
    fourier_fourierInv_eq,hu]

lemma sincSquare_integrable : Integrable sincSquare := by
  have hi := unit_plancherel.1.const_mul (1/2:ℝ)
  rw [← integrable_comp_mul_left_iff sincSquare (by positivity : (2:ℝ)*π ≠ 0)]
  exact hi.congr (.of_forall fun x => by dsimp only [angular];ring)

lemma sincSquare_mass : (∫ p in Ioi (0:ℝ), sincSquare p) = π/2 := by
  have he : (∫ p, sincSquare p) = 2 * (∫ p in Ioi (0:ℝ), sincSquare p) := by
    rw [← integral_comp_abs]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [sincSquare,sq_abs,Real.cos_abs]
  have h := unit_plancherel.2
  unfold angular at h
  rw [integral_const_mul,Measure.integral_comp_mul_left,smul_eq_mul,
    abs_of_pos (by positivity : 0 < ((2:ℝ)*π)⁻¹),he] at h
  field_simp at h
  linarith

def sineIntegral (u : ℝ) : ℝ := ∫ p in (0:ℝ)..u, sinc p

private def boundary (p : ℝ) := (1-cos p)/p

private lemma boundary_small (p : ℝ) : ‖boundary p‖ ≤ |p|/2 := by
  by_cases hp : p = 0
  · simp [boundary,hp]
  rw [boundary,Real.norm_eq_abs,abs_div,abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _)),
    div_le_iff₀ (abs_pos.mpr hp)]
  nlinarith [Real.one_sub_sq_div_two_le_cos (x := p),sq_abs p]

private lemma boundary_large (p : ℝ) : ‖boundary p‖ ≤ 2 / |p| := by
  rw [boundary,Real.norm_eq_abs,abs_div,abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
  exact div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos p]) (abs_nonneg _)

private lemma boundary_continuous : Continuous boundary := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p = 0
  · subst p
    have he : boundary 0 = 0 := by simp [boundary]
    rw [ContinuousAt,he]
    exact squeeze_zero_norm boundary_small (by
      simpa using ((continuous_abs.tendsto (0:ℝ)).div_const 2))
  unfold boundary
  fun_prop (disch := assumption)

private lemma sineIntegral_eq {u : ℝ} (hu : 0 ≤ u) :
    sineIntegral u = (∫ p in (0:ℝ)..u, sincSquare p) + boundary u := by
  have hi := sincSquare_integrable.intervalIntegrable (a := 0) (b := u)
  have hs : IntervalIntegrable sinc volume 0 u := Real.continuous_sinc.intervalIntegrable _ _
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu
    boundary_continuous.continuousOn (f' := fun x => sinc x - sincSquare x)
    (fun x hx => by
      have hx' := hx.1.ne'
      convert ((Real.hasDerivAt_cos x).const_sub 1).div (hasDerivAt_id' x) hx' using 1
      · rfl
      rw [sincSquare,Real.sinc_of_ne_zero hx']
      field_simp) (hs.sub hi)
  rw [intervalIntegral.integral_sub hs hi,show boundary 0 = 0 by simp [boundary]] at he
  unfold sineIntegral
  linarith

lemma sineIntegral_bound {u : ℝ} (hu : 0 ≤ u) : |sineIntegral u| ≤ π/2 + 2 := by
  rw [sineIntegral_eq hu]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hu fun p _ => sincSquare_pos p),
      intervalIntegral.integral_of_le hu,← sincSquare_mass]
    exact setIntegral_mono_set sincSquare_integrable.integrableOn
      (.of_forall sincSquare_pos) (.of_forall fun _ hx => hx.1)
  rw [← Real.norm_eq_abs]
  rcases le_total |u| 1 with h|h
  · exact (boundary_small u).trans (by linarith)
  exact (boundary_large u).trans (div_le_self (by norm_num) h)

theorem sineIntegral_tendsto : Tendsto sineIntegral atTop (𝓝 (π/2)) := by
  have h := intervalIntegral_tendsto_integral_Ioi 0 sincSquare_integrable.integrableOn
    (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  have hb : Tendsto boundary atTop (𝓝 0) :=
    squeeze_zero_norm boundary_large (tendsto_const_nhds.div_atTop tendsto_abs_atTop_atTop)
  rw [sincSquare_mass] at h
  simpa only [add_zero] using (h.add hb).congr' (f₂ := sineIntegral)
    ((eventually_ge_atTop (0:ℝ)).mono fun _ hu => (sineIntegral_eq hu).symm)

lemma sineIntegral_scale {z : ℝ} (hz : z ≠ 0) (R : ℝ) :
    (∫ p in (0:ℝ)..R, z * sinc (z*p)) = sineIntegral (z*R) := by
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left _ hz,
    smul_eq_mul,mul_zero,mul_inv_cancel_left₀ hz,sineIntegral]

lemma sineIntegral_formula {u : ℝ} (hu : 0 ≤ u) :
    sineIntegral u = (∫ p in (0:ℝ)..u, sincSquare p) + (1 - cos u) / u :=
  sineIntegral_eq hu

end Kpz.Profile.Step
