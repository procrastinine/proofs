import Kpz.Profile.WaveSpatial

/-!
# Integrability and Fourier inversion of the covariance profile

At large distances the four-thirds difference estimate and the logarithmic
modulus together give an integrable decay bound. Fourier inversion then
identifies the full cosine transform, including its value at zero.
-/
noncomputable section
open Real Matrix MeasureTheory Filter Set FourierTransform
open scoped Topology
namespace Kpz.Profile

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {G : ℝ → ℝ}
variable {x B L C : ℝ}

private lemma large_distance {D : ℝ} (hD : 0 < D) (hx : π ≤ x) (y : ℝ)
    (hy : 4*π*|y| ≤ D*(π/x)^(5/4:ℝ)*(1+log (π/x)⁻¹)^11) :
    |y| ≤ D*(2*π)^(5/4:ℝ)*2^11*(1+x)^(-5/4:ℝ)*log (2+x)^11 := by
  have hp := pi_gt_three
  have hx' := pi_pos.trans_le hx
  have hl : 1 ≤ log (2+x) := (Real.le_log_iff_exp_le (by positivity)).mpr
    (by linarith [Real.exp_one_lt_three])
  have hl₁ : 0 ≤ log (π/x)⁻¹ := Real.log_nonneg ((one_le_inv₀ (by positivity)).mpr
    ((div_le_one hx').mpr hx))
  have hl₂ : log (π/x)⁻¹ ≤ log (2+x) := by
    apply Real.log_le_log (by positivity)
    rw [inv_div,div_le_iff₀ pi_pos]
    nlinarith
  have hq : π/x ≤ (2*π)/(1+x) := by
    rw [div_le_div_iff₀ hx' (by positivity)]
    nlinarith
  calc
    _ ≤ 4*π*|y| := le_mul_of_one_le_left (abs_nonneg _) (by linarith)
    _ ≤ D*(π/x)^(5/4:ℝ)*(1+log (π/x)⁻¹)^11 := hy
    _ ≤ D*((2*π)/(1+x))^(5/4:ℝ)*(2*log (2+x))^11 := by
      have h := show 0 ≤ 1 + log (π/x)⁻¹ by linarith
      gcongr
      linarith
    _ = _ := by
      rw [Real.div_rpow (by positivity) (by positivity),neg_div,
        Real.rpow_neg (by positivity),mul_pow]
      ring

private lemma bounded_distance {D : ℝ} (hD : 0 ≤ D) (hx : 0 ≤ x) (hu : x ≤ π)
    (y : ℝ) (hy : |y| ≤ D) :
    |y| ≤ (D*(1+π)^(5/4:ℝ)/log 2^11)*(1+x)^(-5/4:ℝ)*log (2+x)^11 := by
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  have hl' := Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith : 2 ≤ 2+x)
  apply hy.trans
  calc
    _ = (D*(1+π)^(5/4:ℝ)/log 2^11)*(1+π)^(-5/4:ℝ)*log 2^11 := by
      rw [neg_div,Real.rpow_neg (by positivity)]
      field_simp
    _ ≤ _ := by
      have h1 : (1+π)^(-5/4:ℝ) ≤ (1+x)^(-5/4:ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
      gcongr

/-- Pointwise decay of the covariance, with the constants absorbed
uniformly on the central spatial interval. -/
theorem CompactApproximation.gamma_decay (ha : CompactApproximation q)
    (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) (hg : StrongLimit q G) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, |gamma G x| ≤ C*(1+|x|)^(-5/4:ℝ)*log (2+|x|)^11 := by
  obtain ⟨B,hB,hG⟩ := hg.bounded hd hH h0 htr
  obtain ⟨L,hL,hm⟩ := ha.modulus hd hH h0 htr hg
  have hB' : 0 < B := by linarith
  have hi := hg.integrable hd hH h0 htr
  let D := (∫ p, |G p|)/π
  let C₁ := (4*L+768*B)*(2*π)^(5/4:ℝ)*2^11
  let C₂ := D*(1+π)^(5/4:ℝ)/log 2^11
  have hD : 0 ≤ D := div_nonneg (integral_nonneg fun _ => abs_nonneg _) pi_pos.le
  have hC₁ : 0 < C₁ := by unfold C₁; positivity
  refine ⟨max C₁ C₂,hC₁.trans_le (le_max_left _ _),fun x => ?_⟩
  have hl : 0 ≤ log (2+|x|) := Real.log_nonneg (by linarith [abs_nonneg x])
  have he : gamma G x = gamma G |x| := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx,gamma_even]
  rw [he]
  rcases le_total π |x| with hx|hx
  · have h := hg.gamma_cutoff hd hH h0 htr hB'.le hG hm hx
    apply (large_distance (by positivity) hx _ h).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (by positivity)) (by positivity)
  · apply (bounded_distance hD (abs_nonneg _) hx _ (gamma_bound hi _)).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (by positivity)) (by positivity)

private lemma logarithmic_tail :
    ∀ᶠ x : ℝ in atTop, log (2+x)^11 ≤ x^(1/8:ℝ) := by
  have ht : Tendsto (fun x : ℝ => 2*x) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  have h := (isLittleO_log_rpow_rpow_atTop (11:ℝ) (by norm_num : (0:ℝ)<1/8)).bound
    (by positivity : 0 < ((2:ℝ)^(1/8:ℝ))⁻¹)
  filter_upwards [ht.eventually h,eventually_ge_atTop (2:ℝ)] with x h hx
  have hx' : 0 < x := by linarith
  simp only [Real.norm_eq_abs,Real.rpow_ofNat,abs_of_pos
    (Real.rpow_pos_of_pos (by positivity : 0 < 2*x) _)] at h
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hx'.le,
    inv_mul_cancel_left₀ (by positivity)] at h
  exact (pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1 ≤ 2+x))
    (Real.log_le_log (by positivity) (by linarith : 2+x ≤ 2*x)) 11).trans
      ((le_abs_self _).trans h)

private lemma integrable_even_tail {f : ℝ → ℝ} (hf : Continuous f) (he : Function.Even f)
    (hC : 0 < C) (hb : ∀ x, |f x| ≤ C*(1+|x|)^(-5/4:ℝ)*log (2+|x|)^11) : Integrable f := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (logarithmic_tail.and (eventually_ge_atTop (1:ℝ)))
  have ha : 0 < A := zero_lt_one.trans_le (hA A le_rfl).2
  have hi : IntegrableOn f (Ioi A) := by
    have hw := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-9/8:ℝ) < -1) ha).const_mul C
    apply Integrable.mono' hw hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    have hx' := ha.trans hx
    have h := hb x
    rw [abs_of_pos hx'] at h
    rw [Real.norm_eq_abs]
    apply h.trans
    have hw' : (1+x)^(-5/4:ℝ) ≤ x^(-5/4:ℝ) :=
      Real.rpow_le_rpow_of_nonpos hx' (by linarith) (by norm_num)
    have hl := (hA x hx.le).1
    have hl' : 0 ≤ log (2+x) := Real.log_nonneg (by linarith)
    calc
      _ ≤ C*x^(-5/4:ℝ)*x^(1/8:ℝ) := by gcongr
      _ = _ := by rw [mul_assoc,← Real.rpow_add hx']; norm_num
  have hi' : IntegrableOn f (Iio (-A)) := by
    have h := ((integrable_indicator_iff measurableSet_Ioi).mpr hi).comp_neg
    apply (integrable_indicator_iff measurableSet_Iio).mp
    refine h.congr (.of_forall fun x => ?_)
    simp only [indicator_apply,mem_Ioi,mem_Iio,he x]
    simp only [show A < -x ↔ x < -A by constructor <;> intro hh <;> linarith]
  have ht : IntegrableOn f (Iio (-A) ∪ Icc (-A) A ∪ Ioi A) :=
    (hi'.union hf.integrableOn_Icc).union hi
  apply integrableOn_univ.mp
  exact ht.mono_set fun z _ => by
    rcases lt_or_ge z (-A) with hz|hz
    · exact .inl (.inl hz)
    rcases le_or_gt z A with hz'|hz'
    · exact .inl (.inr ⟨hz,hz'⟩)
    exact .inr hz'

theorem CompactApproximation.gamma_integrable (ha : CompactApproximation q)
    (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) (hg : StrongLimit q G) :
    Integrable (gamma G) := by
  obtain ⟨C,hC,h⟩ := ha.gamma_decay hd hH h0 htr hg
  exact integrable_even_tail (gamma_continuous (hg.integrable hd hH h0 htr)
    (hg.even hd hH h0 htr)) (gamma_even G) hC h

/-- Angular normalization of the cosine transform, valid at every momentum. -/
theorem gamma_transform (hi : Integrable G) (he : Function.Even G) (hc : Continuous G)
    (hg : Integrable (gamma G)) (p : ℝ) :
    (∫ x, cos (p*x)*gamma G x) = 2*G p := by
  let H := fun ξ : ℝ => π*gamma G (2*π*ξ)
  have hH : Integrable H := (hg.comp_mul_left' (by positivity : 2*π ≠ 0)).const_mul π
  have hHe : Function.Even H := by
    intro ξ
    simp only [H,mul_neg,gamma_even G (2*π*ξ)]
  have hs : 𝓕 (fun y => (G y : ℂ)) = fun ξ => (H ξ : ℂ) :=
    funext (gamma_spectrum hi he)
  have hi' : Integrable (𝓕 (fun y => (G y : ℂ))) := by
    rw [hs]
    exact hH.ofReal
  have he' := congrFun (Continuous.fourierInv_fourier_eq
    (show Continuous (fun y => (G y : ℂ)) by fun_prop) hi.ofReal hi') p
  rw [Real.fourierInv_eq_fourier_neg,hs] at he'
  change spectrum H (-p) = (G p : ℂ) at he'
  rw [spectrum_even hH hHe] at he'
  have h := Complex.ofReal_injective he'
  let f := fun x => cos (p*x)*gamma G x
  have hf : (fun ξ => cos (2*π*(-p)*ξ)*H ξ) = fun ξ => π*f (2*π*ξ) := by
    funext ξ
    rw [show 2*π*(-p)*ξ = -(p*(2*π*ξ)) by ring,cos_neg]
    unfold H f
    ring
  rw [hf,integral_const_mul,Measure.integral_comp_mul_left f,smul_eq_mul,
    abs_of_pos (by positivity : 0 < (2*π)⁻¹)] at h
  change (∫ x, f x) = _
  rw [← h]
  field_simp

/-- The integral of the covariance equals the asymptotic second moment. -/
theorem CompactApproximation.gamma_mass (ha : CompactApproximation q)
    (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) (hg : StrongLimit q G) :
    (∫ x, gamma G x) = 2*G 0 := by
  simpa only [zero_mul,cos_zero,one_mul] using gamma_transform
    (hg.integrable hd hH h0 htr) (hg.even hd hH h0 htr) hg.continuous
    (ha.gamma_integrable hd hH h0 htr hg) 0

end Kpz.Profile
