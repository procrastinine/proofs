import Kpz.ThermalTransport.Spatial

/-!
# Fractional moments from Gaussian averages

The fractional kernel is a superposition of Gaussian weights of all widths.
A family of functions of the momentum whose Gaussian averages converge, with
a rate that is uniform over the wide range of widths, has convergent
fractional moments as soon as it obeys a quadratic bound near zero momentum
up to small powers of the time. No pointwise convergence in the momentum is
needed.
-/

noncomputable section

open Filter Real MeasureTheory Set
open scoped Topology
open Kpz.Transport (weight weight_nonneg momentNormalizer momentNormalizer_pos kernelMajorant
  kernelMajorant_integrable)

namespace Kpz.ThermalTransport

/-- The average of `m` over positive momenta with the Gaussian weight `exp (-(μ p)²)`. -/
def gaussMean (m : ℝ → ℝ) (μ : ℝ) : ℝ :=
  2*μ/√π*∫ p in Ioi 0, m p*exp (-(μ*p)^2)

lemma gauss_integrable {μ : ℝ} (hμ : 0 < μ) {ℓ : ℝ} (hℓ : -1 < ℓ) :
    IntegrableOn (fun p : ℝ => p^ℓ*exp (-(μ*p)^2)) (Ioi 0) := by
  refine (integrableOn_rpow_mul_exp_neg_mul_sq (b := μ^2) (by positivity) hℓ).congr_fun
    (fun p _ => ?_) measurableSet_Ioi
  simp only
  rw [mul_pow,neg_mul]

lemma gauss_weight {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (fun p : ℝ => exp (-(μ*p)^2)) (Ioi 0) :=
  (gauss_integrable hμ (ℓ := 0) (by norm_num)).congr_fun
    (fun p _ => by simp only [rpow_zero,one_mul]) measurableSet_Ioi

lemma gauss_mul {m : ℝ → ℝ} (hm : Measurable m) {A : ℝ} (hA : ∀ p, |m p| ≤ A) {μ : ℝ}
    (hμ : 0 < μ) : IntegrableOn (fun p : ℝ => m p*exp (-(μ*p)^2)) (Ioi 0) := by
  refine ((gauss_weight hμ).const_mul A).mono' (hm.mul (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_right (hA p) (exp_pos _).le

/-- Dilation of the momentum. -/
lemma gaussMean_scale (m : ℝ → ℝ) {a : ℝ} (ha : 0 < a) (μ : ℝ) :
    gaussMean (fun p => m (p/a)) μ = gaussMean m (a*μ) := by
  unfold gaussMean
  have h := integral_comp_mul_left_Ioi (fun p => m p*exp (-(a*μ*p)^2)) 0 (inv_pos.mpr ha)
  rw [mul_zero,inv_inv,smul_eq_mul] at h
  have h₂ : (∫ p in Ioi 0, m (p/a)*exp (-(μ*p)^2)) =
      ∫ p in Ioi 0, m (a⁻¹*p)*exp (-(a*μ*(a⁻¹*p))^2) := by
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only
    rw [inv_mul_eq_div,show a*μ*(p/a) = μ*p by field_simp]
  rw [h₂,h]
  ring

lemma gaussMean_const (A : ℝ) {μ : ℝ} (hμ : 0 < μ) : gaussMean (fun _ => A) μ = A := by
  have h := integral_gaussian_Ioi (μ^2)
  have h₁ : (fun p : ℝ => exp (-(μ*p)^2)) = fun p => exp (-μ^2*p^2) := by
    funext p; rw [mul_pow,neg_mul]
  have h₂ : (∫ p in Ioi (0:ℝ), A*exp (-(μ*p)^2)) = A*(√(π/μ^2)/2) := by
    rw [integral_const_mul,h₁,h]
  unfold gaussMean
  rw [h₂,Real.sqrt_div pi_pos.le,Real.sqrt_sq hμ.le]
  have h₃ : 0 < √π := Real.sqrt_pos.mpr pi_pos
  generalize √π = w at h₃
  field_simp

lemma gaussMean_nonneg {m : ℝ → ℝ} (hm : ∀ p, 0 ≤ m p) {μ : ℝ} (hμ : 0 < μ) :
    0 ≤ gaussMean m μ :=
  mul_nonneg (by positivity) (integral_nonneg fun p => mul_nonneg (hm p) (exp_pos _).le)

lemma gaussMean_le {m : ℝ → ℝ} (hm : ∀ p, 0 ≤ m p) {A : ℝ} (hA : ∀ p, m p ≤ A) {μ : ℝ}
    (hμ : 0 < μ) : gaussMean m μ ≤ A := by
  rw [← gaussMean_const A hμ]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact integral_mono_of_nonneg (ae_of_all _ fun p => mul_nonneg (hm p) (exp_pos _).le)
    ((gauss_weight hμ).const_mul A)
    (ae_of_all _ fun p => mul_le_mul_of_nonneg_right (hA p) (exp_pos _).le)

lemma gaussMean_quadratic : ∃ K : ℝ, 0 < K ∧ ∀ {m : ℝ → ℝ}, (∀ p, 0 ≤ m p) → ∀ {C : ℝ},
    (∀ p, m p ≤ C*p^2) → ∀ {μ : ℝ}, 0 < μ → gaussMean m μ ≤ K*C*μ^(-2:ℝ) := by
  obtain ⟨I,hI⟩ : ∃ I, I = ∫ p in Ioi (0:ℝ), p^2*exp (-(1*p)^2) := ⟨_,rfl⟩
  have hI₀ : 0 ≤ I := by rw [hI]; exact integral_nonneg fun p => by positivity
  refine ⟨2*1/√π*I+1,by positivity,fun {m} hm {C} hC {μ} hμ => ?_⟩
  have hC₀ : 0 ≤ C := by have := (hm 1).trans (hC 1); simpa using this
  have hi : IntegrableOn (fun p : ℝ => p^2*exp (-(1*p)^2)) (Ioi 0) :=
    (gauss_integrable one_pos (ℓ := 2) (by norm_num)).congr_fun
      (fun p _ => by simp only [rpow_two]) measurableSet_Ioi
  have h₁ := gaussMean_scale m hμ 1
  rw [mul_one] at h₁
  rw [← h₁]
  have h₂ : (∫ p in Ioi (0:ℝ), m (p/μ)*exp (-(1*p)^2)) ≤ C/μ^2*I := by
    rw [hI,← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun p => mul_nonneg (hm _) (exp_pos _).le)
      (hi.const_mul _) (ae_of_all _ fun p => ?_)
    calc _ ≤ C*(p/μ)^2*exp (-(1*p)^2) := mul_le_mul_of_nonneg_right (hC _) (exp_pos _).le
      _ = _ := by ring
  have h₃ : μ^(-2:ℝ) = 1/μ^2 := by rw [Real.rpow_neg hμ.le,Real.rpow_two,one_div]
  rw [h₃]
  unfold gaussMean
  calc _ ≤ 2*1/√π*(C/μ^2*I) := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = 2*1/√π*I*(C*(1/μ^2)) := by ring
    _ ≤ (2*1/√π*I+1)*(C*(1/μ^2)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

/-- The constant that relates the fractional kernel to the Gaussian weights. -/
def gaussConstant (ℓ : ℝ) : ℝ := 2/√π*∫ u in Ioi 0, u^ℓ*exp (-u^2)

lemma gaussConstant_pos {ℓ : ℝ} (hℓ : 0 < ℓ) : 0 < gaussConstant ℓ := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := ℓ) (by norm_num) (by linarith)
  simp only [rpow_two] at h
  unfold gaussConstant
  rw [h]
  have := Real.Gamma_pos_of_pos (show 0 < (ℓ+1)/2 by linarith)
  positivity

lemma gauss_superposition {ℓ : ℝ} {p : ℝ} (hp : 0 < p) :
    ∫ μ in Ioi 0, μ^ℓ*exp (-(μ*p)^2) = weight ℓ p*∫ u in Ioi 0, u^ℓ*exp (-u^2) := by
  have h := integral_comp_mul_right_Ioi (fun u : ℝ => u^ℓ*exp (-u^2)) 0 hp
  rw [zero_mul,smul_eq_mul] at h
  have h₂ : (∫ μ in Ioi 0, (μ*p)^ℓ*exp (-(μ*p)^2)) = p^ℓ*∫ μ in Ioi 0, μ^ℓ*exp (-(μ*p)^2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    rw [Real.mul_rpow (le_of_lt hμ) hp.le]
    ring
  rw [h₂] at h
  have h₃ : p^ℓ ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
  have h₄ : weight ℓ p = p⁻¹/p^ℓ := by
    unfold weight
    rw [abs_of_pos hp,Real.rpow_sub hp,Real.rpow_neg_one]
  rw [h₄,div_mul_eq_mul_div,← h,mul_div_cancel_left₀ _ h₃]

/-- **The fractional moment as an average of Gaussian averages.** -/
theorem gauss_moment {m : ℝ → ℝ} (hm : Measurable m) (hm₀ : ∀ p, 0 ≤ m p) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hi : IntegrableOn (fun p => m p*weight ℓ p) (Ioi 0)) :
    IntegrableOn (fun μ => μ^(ℓ-1)*gaussMean m μ) (Ioi 0) ∧
    ∫ μ in Ioi 0, μ^(ℓ-1)*gaussMean m μ = gaussConstant ℓ*∫ p in Ioi 0, m p*weight ℓ p := by
  obtain ⟨J,hJ⟩ : ∃ J, J = ∫ u in Ioi (0:ℝ), u^ℓ*exp (-u^2) := ⟨_,rfl⟩
  obtain ⟨F,hF⟩ : ∃ F : ℝ × ℝ → ℝ, F = fun z => z.1^ℓ*(m z.2*exp (-(z.1*z.2)^2)) := ⟨_,rfl⟩
  have hFm : Measurable F := by rw [hF]; fun_prop
  have hF₀ : ∀ᵐ p ∂(volume.restrict (Ioi (0:ℝ))), ∀ μ ∈ Ioi (0:ℝ), 0 ≤ F (μ,p) :=
    ae_of_all _ fun p μ hμ => by
      rw [hF]; exact mul_nonneg (Real.rpow_nonneg (le_of_lt hμ) _)
        (mul_nonneg (hm₀ p) (exp_pos _).le)
  have hin (p : ℝ) (hp : p ∈ Ioi (0:ℝ)) : ∫ μ in Ioi 0, F (μ,p) = m p*weight ℓ p*J := by
    have h₁ : (fun μ => F (μ,p)) = fun μ => m p*(μ^ℓ*exp (-(μ*p)^2)) := by
      rw [hF]; funext μ; simp only; ring
    rw [h₁,integral_const_mul,gauss_superposition hp,hJ,mul_assoc]
  have hprod : Integrable F ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff' hFm.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
      have h₁ := (gauss_integrable (μ := p) hp (ℓ := ℓ) (by linarith)).const_mul (m p)
      refine h₁.congr (ae_of_all _ fun μ => ?_)
      rw [hF]; simp only; rw [mul_comm p μ]; ring
    · refine (hi.mul_const J).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi,hF₀] with p hp hp₀
      rw [← hin p hp]
      refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
      exact (Real.norm_of_nonneg (hp₀ μ hμ)).symm
  have hout (μ : ℝ) (hμ : μ ∈ Ioi (0:ℝ)) :
      2/√π*∫ p in Ioi 0, F (μ,p) = μ^(ℓ-1)*gaussMean m μ := by
    have h₁ : (fun p => F (μ,p)) = fun p => μ^ℓ*(m p*exp (-(μ*p)^2)) := by rw [hF]
    have h₂ : μ^ℓ = μ^(ℓ-1)*μ := by
      rw [← Real.rpow_add_one (ne_of_gt hμ),sub_add_cancel]
    rw [h₁,integral_const_mul,h₂]
    unfold gaussMean
    ring
  constructor
  · exact (hprod.integral_prod_left.const_mul (2/√π)).congr
      ((ae_restrict_mem measurableSet_Ioi).mono hout)
  · rw [← setIntegral_congr_fun measurableSet_Ioi hout,integral_const_mul,integral_integral_swap
      (f := fun μ p => F (μ,p)) hprod,setIntegral_congr_fun measurableSet_Ioi hin,
      integral_mul_const,gaussConstant,hJ]
    ring

/-- **Convergence of fractional moments.** The functions `f t` are bounded and obey a quadratic
bound up to every small power of `t`. If their Gaussian averages converge to those of `M`, with a
power of `t` as the rate for all widths `λ ≥ 1`, the fractional moments converge. -/
theorem fractional_limit {f : ℝ → ℝ → ℝ} {M : ℝ → ℝ} (hf : ∀ t, Measurable (f t))
    (hf₀ : ∀ t p, 0 ≤ f t p) (hM : Measurable M) (hM₀ : ∀ p, 0 ≤ M p) {A B η : ℝ}
    (hη : 0 < η) (hfA : ∀ᶠ t in atTop, ∀ p, f t p ≤ A) (hMA : ∀ p, M p ≤ A)
    (hMq : ∀ p, M p ≤ A*p^2)
    (hq : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ∀ p, f t p ≤ C*t^ε*p^2)
    (hl : ∀ s : ℝ, 0 < s → Tendsto (fun t => gaussMean (f t) s) atTop (𝓝 (gaussMean M s)))
    (hr : ∀ᶠ t : ℝ in atTop, ∀ s : ℝ, 1 ≤ s → |gaussMean (f t) s - gaussMean M s| ≤ B*t^(-η))
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 2) :
    Tendsto (fun t => ∫ p in Ioi 0, f t p*weight ℓ p) atTop
      (𝓝 (∫ p in Ioi 0, M p*weight ℓ p)) := by
  obtain ⟨K,hK,hKq⟩ := gaussMean_quadratic
  have hA₀ : 0 ≤ A := (hM₀ 0).trans (hMA 0)
  have hB₀ : 0 ≤ B := by
    obtain ⟨t,ht,ht₀⟩ := (hr.and (eventually_gt_atTop 0)).exists
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (ht 1 le_rfl))
      (Real.rpow_pos_of_pos ht₀ _)
  -- the interpolation exponent
  obtain ⟨θ,hθ⟩ : ∃ θ, θ = (2-ℓ)/4 := ⟨_,rfl⟩
  have hθ₀ : 0 < θ := by rw [hθ]; linarith
  have hθ₁ : θ < 1 := by rw [hθ]; linarith
  obtain ⟨C,hC⟩ := hq (η*θ) (by positivity)
  have hC' : ∀ᶠ t : ℝ in atTop, ∀ p, f t p ≤ |C| * t^(η*θ)*p^2 := by
    filter_upwards [hC,eventually_gt_atTop (0:ℝ)] with t ht ht₀ p
    refine (ht p).trans ?_
    have := le_abs_self C
    gcongr
  have hint {m : ℝ → ℝ} (hm : Measurable m) (hm₀ : ∀ p, 0 ≤ m p) {D : ℝ} (hD : 0 ≤ D)
      (h₁ : ∀ p, m p ≤ D) (h₂ : ∀ p, m p ≤ D*p^2) :
      IntegrableOn (fun p => m p*weight ℓ p) (Ioi 0) := by
    refine (fractional_upper hℓ hℓ' one_pos hm hm₀ (C := D) fun p => ?_).1
    rw [one_mul,mul_min_of_nonneg _ _ hD]
    exact le_min (h₂ p) ((h₁ p).trans (by linarith))
  have hMi := hint hM hM₀ hA₀ hMA hMq
  have hc := gaussConstant_pos hℓ
  -- the averages over the widths
  have key : Tendsto (fun t => ∫ s in Ioi 0, s^(ℓ-1)*gaussMean (f t) s) atTop
      (𝓝 (∫ s in Ioi 0, s^(ℓ-1)*gaussMean M s)) := by
    obtain ⟨G,hG⟩ : ∃ G : ℝ → ℝ, G = fun s => if s ≤ 1 then A*s^(ℓ-1) else
        (K*A+(B+K*|C|))*s^(ℓ-1-2*(1-θ)) := ⟨_,rfl⟩
    have hGi : IntegrableOn G (Ioi 0) := by
      rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
      refine IntegrableOn.union ?_ ?_
      · have h₁ : IntegrableOn (fun s : ℝ => A*s^(ℓ-1)) (Ioc 0 1) :=
          ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
            (show -1 < ℓ-1 by linarith)).1).const_mul A
        refine h₁.congr_fun (fun s hs => ?_) measurableSet_Ioc
        rw [hG]; simp only; rw [if_pos hs.2]
      · have h₁ : IntegrableOn (fun s : ℝ => (K*A+(B+K*|C|))*s^(ℓ-1-2*(1-θ))) (Ioi 1) :=
          (integrableOn_Ioi_rpow_of_lt (by rw [hθ]; linarith) one_pos).const_mul _
        refine h₁.congr_fun (fun s hs => ?_) measurableSet_Ioi
        rw [hG]; simp only; rw [if_neg (not_le.mpr hs)]
    refine tendsto_integral_filter_of_dominated_convergence G ?_ ?_ hGi ?_
    · filter_upwards [hfA,hC',eventually_gt_atTop (0:ℝ)] with t h₁ h₂ ht₀
      obtain ⟨D,hD⟩ : ∃ D, D = A+|C| * t^(η*θ) := ⟨_,rfl⟩
      have hD₁ : 0 ≤ |C| * t^(η*θ) := by positivity
      refine (gauss_moment (hf t) (hf₀ t) hℓ (hint (hf t) (hf₀ t) (D := D) (by rw [hD]; linarith)
        (fun p => (h₁ p).trans (by rw [hD]; linarith)) fun p => (h₂ p).trans
          (mul_le_mul_of_nonneg_right (by rw [hD]; linarith) (sq_nonneg p)))).1.aestronglyMeasurable
    · filter_upwards [hfA,hC',hr,eventually_ge_atTop (1:ℝ)] with t h₁ h₂ h₃ ht
      have ht₀ : 0 < t := by linarith
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs₀ : 0 < s := hs
      have hg := gaussMean_nonneg (hf₀ t) hs₀
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hs₀.le _) hg),hG]
      simp only
      split_ifs with h
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (gaussMean_le (hf₀ t) h₁ hs₀)
          (Real.rpow_nonneg hs₀.le _)
      · have hs₁ : 1 ≤ s := (not_le.mp h).le
        obtain ⟨E,hE⟩ : ∃ E, E = gaussMean (f t) s := ⟨_,rfl⟩
        have e₁ : E ≤ K*A*s^(-2:ℝ) + B*t^(-η) := by
          have a₁ := (abs_le.mp (h₃ s hs₁)).2
          have a₂ := hKq hM₀ hMq hs₀
          rw [← hE] at a₁
          linarith
        have e₂ : E ≤ K*|C| * t^(η*θ)*s^(-2:ℝ) := by
          have a₁ := hKq (hf₀ t) (h₂) hs₀
          rw [← hE] at a₁
          linarith
        obtain ⟨u,hu⟩ : ∃ u, u = s^(-2:ℝ) := ⟨_,rfl⟩
        have hu₀ : 0 < u := by rw [hu]; positivity
        have hu₁ : u ≤ 1 := by
          rw [hu]; exact Real.rpow_le_one_of_one_le_of_nonpos hs₁ (by norm_num)
        have hv : s^(-(2*(1-θ))) = u^(1-θ) := by
          rw [hu,← Real.rpow_mul hs₀.le]; congr 1; ring
        rw [← hu] at e₁ e₂
        have hu₂ : u ≤ u^(1-θ) := by
          conv_lhs => rw [← Real.rpow_one u]
          exact Real.rpow_le_rpow_of_exponent_ge hu₀ hu₁ (by linarith)
        -- the smaller of the two bounds is below their geometric mean
        have e₃ : min (B*t^(-η)) (K*|C| * t^(η*θ)*u) ≤ (B+K*|C|)*u^(1-θ) := by
          rcases le_total (t^(-η)) u with h₄ | h₄
          · refine (min_le_left _ _).trans ?_
            calc _ ≤ B*u^(1-θ) := mul_le_mul_of_nonneg_left (h₄.trans hu₂) hB₀
              _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
                (by positivity)
          · refine (min_le_right _ _).trans ?_
            have h₅ : t^(η*θ)*u ≤ u^(1-θ) := by
              have h₆ : t^(η*θ) ≤ u^(-θ) := by
                have := Real.rpow_le_rpow_of_nonpos hu₀ h₄ (show -θ ≤ 0 by linarith)
                rwa [← Real.rpow_mul ht₀.le,show -η*(-θ) = η*θ by ring] at this
              calc _ ≤ u^(-θ)*u := mul_le_mul_of_nonneg_right h₆ hu₀.le
                _ = u^(1-θ) := by rw [← Real.rpow_add_one hu₀.ne']; congr 1; ring
            calc _ = K*|C| * (t^(η*θ)*u) := by ring
              _ ≤ K*|C| * u^(1-θ) := mul_le_mul_of_nonneg_left h₅ (by positivity)
              _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB₀) (by positivity)
        have e₄ : E ≤ K*A*u + min (B*t^(-η)) (K*|C| * t^(η*θ)*u) := by
          rw [← min_add_add_left]
          exact le_min e₁ (e₂.trans (le_add_of_nonneg_left (by positivity)))
        have e₅ : E ≤ (K*A+(B+K*|C|))*u^(1-θ) := by
          have := mul_le_mul_of_nonneg_left hu₂ (show 0 ≤ K*A by positivity)
          rw [add_mul]
          linarith
        rw [← hE,show ℓ-1-2*(1-θ) = (ℓ-1)+(-(2*(1-θ))) by ring,Real.rpow_add hs₀,hv]
        calc _ ≤ s^(ℓ-1)*((K*A+(B+K*|C|))*u^(1-θ)) :=
              mul_le_mul_of_nonneg_left e₅ (by positivity)
          _ = _ := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact (hl s hs).const_mul _
  rw [(gauss_moment hM hM₀ hℓ hMi).2] at key
  have h := key.const_mul (gaussConstant ℓ)⁻¹
  rw [inv_mul_cancel_left₀ hc.ne'] at h
  refine h.congr' ?_
  filter_upwards [hfA,hC',eventually_gt_atTop (0:ℝ)] with t h₁ h₂ ht₀
  obtain ⟨D,hD⟩ : ∃ D, D = A+|C| * t^(η*θ) := ⟨_,rfl⟩
  have hD₁ : 0 ≤ |C| * t^(η*θ) := by positivity
  rw [(gauss_moment (hf t) (hf₀ t) hℓ (hint (hf t) (hf₀ t) (D := D) (by rw [hD]; linarith)
    (fun p => (h₁ p).trans (by rw [hD]; linarith)) fun p => (h₂ p).trans
      (mul_le_mul_of_nonneg_right (by rw [hD]; linarith) (sq_nonneg p)))).2,
    inv_mul_cancel_left₀ hc.ne']

end Kpz.ThermalTransport
