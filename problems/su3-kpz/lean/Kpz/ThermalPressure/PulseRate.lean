import Kpz.ThermalPressure.PulseLimit

/-!
# The rate of convergence of the second difference

For a fixed test function the error in the limit of the second difference is
bounded by the error of the phase, with a constant that does not depend on
the phase. The limiting phase is assumed to be Hölder continuous of order one
half, so that the sum over the integers can be compared with the integral.
-/

noncomputable section

open Real Filter MeasureTheory SchwartzMap
open scoped Topology

namespace Kpz.ThermalPressure.Pulse

variable (φ : 𝓢(ℝ,ℂ))

/-- The error of the second difference, with decay. -/
lemma bump_rate (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ h x : ℝ, 0 ≤ h → h ≤ 1 →
    ‖bump φ (h^2) x - (h^2:ℝ)^2*first (first φ) x‖ ≤ C*h^5/(1+|x|)^k := by
  obtain ⟨C₁,hC₁,h₁⟩ := bump_limit φ
  obtain ⟨C₂,hC₂,h₂⟩ := bump_bound φ (2*k)
  obtain ⟨C₃,hC₃,h₃⟩ := decay (first (first φ)) (2*k)
  refine ⟨C₁+C₂+C₃,by positivity,fun h x hh hh' => ?_⟩
  have hs : h^2 ≤ 1 := pow_le_one₀ hh hh'
  have a₁ := h₁ (h^2) x (by positivity) hs
  have a₂ := h₂ (h^2) x (by positivity) hs
  have a₃ := h₃ x
  obtain ⟨w,hw⟩ : ∃ w : ℝ, w = (1+|x|)^k := ⟨_,rfl⟩
  have hw₀ : 0 < w := by rw [hw]; positivity
  have hw₂ : (1+|x|)^(2*k) = w^2 := by rw [hw,← pow_mul,mul_comm]
  rw [hw₂] at a₂ a₃
  obtain ⟨z,hz⟩ : ∃ z, z = ‖bump φ (h^2) x - (h^2:ℝ)^2*first (first φ) x‖ := ⟨_,rfl⟩
  have hz₀ : 0 ≤ z := by rw [hz]; exact norm_nonneg _
  have b₁ : z ≤ C₁*h^6 := by rw [hz]; refine a₁.trans (le_of_eq (by ring))
  have b₂ : z ≤ (C₂+C₃)*h^4/w^2 := by
    rw [hz]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg h)]
    calc _ ≤ C₂*(h^2)^2/w^2 + (h^2)^2*(C₃/w^2) := by gcongr
      _ = _ := by ring
  rw [← hz,← hw]
  have b₃ : z^2 ≤ ((C₁+C₂+C₃)*h^5/w)^2 := by
    calc z^2 = z*z := sq z
      _ ≤ (C₁*h^6)*((C₂+C₃)*h^4/w^2) := mul_le_mul b₁ b₂ hz₀ (by positivity)
      _ = (C₁*(C₂+C₃))*(h^5/w)^2 := by ring
      _ ≤ (C₁+C₂+C₃)^2*(h^5/w)^2 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        nlinarith [mul_pos hC₁ hC₂,mul_pos hC₁ hC₃,mul_pos hC₂ hC₃,sq_nonneg C₁,sq_nonneg (C₂+C₃)]
      _ = _ := by ring
  exact (sq_le_sq₀ hz₀ (by positivity)).mp b₃

/-- The oscillation of a test function, with decay. -/
lemma oscillation (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ h x y : ℝ, h ≤ 1 → |y-x| ≤ h →
    ‖φ y - φ x‖ ≤ C*h/(1+|x|)^k := by
  obtain ⟨C,hC,hb⟩ := decay (first φ) k
  refine ⟨C*2^k,by positivity,fun h x y hh hy => ?_⟩
  have h₀ : 0 ≤ h := (abs_nonneg _).trans hy
  have := (convex_Icc (x-h) (x+h)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hasDeriv φ z).hasDerivWithinAt) (C := C*(2^k/(1+|x|)^k)) (fun z hz => ?_)
    (x := x) (y := y) ⟨by linarith,by linarith⟩
    ⟨by linarith [(abs_le.mp hy).1],by linarith [(abs_le.mp hy).2]⟩
  · refine this.trans ?_
    rw [Real.norm_eq_abs]
    calc _ ≤ C*(2^k/(1+|x|)^k)*h := mul_le_mul_of_nonneg_left hy (by positivity)
      _ = _ := by ring
  · refine (hb z).trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (weight_near hh (abs_le.mpr
      ⟨by linarith [hz.1],by linarith [hz.2]⟩) k) hC.le

/-- **The rate of the limit of the second difference.** The constant depends on the test and on
the growth exponent only. -/
theorem pulse_rate (a : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ {W : ℤ → ℝ} {Φ : ℝ → ℝ} {K δ N : ℝ}, 1 ≤ N →
    0 ≤ δ → δ ≤ 1 → 0 ≤ K → Continuous Φ → (∀ x, |Φ x| ≤ K*(1+|x|)^a) →
    (∀ x y, |x-y| ≤ 1 → |Φ x - Φ y| ≤ K*Real.sqrt |x-y|) →
    (∀ n : ℤ, |W n/N^2 - Φ ((n:ℝ)/N^2)| ≤ K*(1+|(n:ℝ)/N^2|)^a*N^(-δ)) →
    ‖(∑' n : ℤ, φ ((n:ℝ)/N^2)*((W (n+1) + W (n-1) - 2*W n : ℝ):ℂ)) -
      ∫ x, first (first φ) x*(Φ x:ℂ)‖ ≤ B*K*N^(-δ) := by
  obtain ⟨C₁,hC₁,h₁⟩ := bump_rate φ (a+2)
  obtain ⟨C₂,hC₂,h₂⟩ := decay (first (first φ)) (a+2)
  obtain ⟨C₃,hC₃,h₃⟩ := oscillation (first (first φ)) (a+2)
  obtain ⟨C₄,hC₄,h₄⟩ := bump_bound φ (a+2)
  obtain ⟨I,hI⟩ : ∃ I, I = ∫ x : ℝ, 1/(1+|x|)^2 := ⟨_,rfl⟩
  have hgi : Integrable fun x : ℝ => 1/(1+|x|)^2 := by
    have h₁ := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)
    refine h₁.congr (ae_of_all _ fun x => ?_)
    simp only [Real.norm_eq_abs]
    rw [Real.rpow_neg (by positivity),one_div]
    norm_cast
  have hI₀ : 0 ≤ I := by rw [hI]; exact integral_nonneg fun x => by positivity
  refine ⟨(4*(2*C₁+2*C₂)+C₃)*I+1,by positivity,?_⟩
  intro W Φ K δ N hN hδ hδ' hK hΦ hb hosc hW
  have hN₀ : 0 < N := by linarith
  have hN₂ : 0 < N^2 := by positivity
  obtain ⟨h,hh⟩ : ∃ h, h = 1/N := ⟨_,rfl⟩
  have hh₀ : 0 < h := by rw [hh]; positivity
  have hh₁ : h ≤ 1 := by rw [hh,div_le_one hN₀]; exact hN
  have hhN : h^2 = 1/N^2 := by rw [hh]; ring
  have hNh : N*h = 1 := by rw [hh]; field_simp
  have hr : h ≤ N^(-δ) := by
    rw [hh,one_div,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hr₁ : N^(-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN (by linarith)
  have hr₀ : 0 < N^(-δ) := Real.rpow_pos_of_pos hN₀ _
  have hη : h^2 ≤ 1 := pow_le_one₀ hh₀.le hh₁
  have hw : ∀ n : ℤ, |W n/N^2| ≤ 2*K*(1+|(n:ℝ)*h^2|)^a := fun n => by
    have a₁ := hW n
    have a₂ := hb ((n:ℝ)/N^2)
    have a₃ := abs_sub_abs_le_abs_sub (W n/N^2) (Φ ((n:ℝ)/N^2))
    have a₄ : K*(1+|(n:ℝ)/N^2|)^a*N^(-δ) ≤ K*(1+|(n:ℝ)/N^2|)^a :=
      mul_le_of_le_one_right (by positivity) hr₁
    rw [hhN,mul_one_div]
    linarith
  have hw' : ∀ n : ℤ, |W n| ≤ N^2*(2*K)*(1+|(n:ℝ)*h^2|)^a := fun n => by
    have a₁ := hw n
    rw [abs_div,abs_of_pos hN₂,div_le_iff₀ hN₂] at a₁
    linarith
  obtain ⟨F,hF⟩ : ∃ F : ℝ → ℂ, F = fun x =>
      ((N^2:ℝ):ℂ)*(bump φ (h^2) ((⌊x*N^2⌋:ℝ)*h^2)*(W ⌊x*N^2⌋:ℂ)) := ⟨_,rfl⟩
  have hnear (x : ℝ) : |(⌊x*N^2⌋:ℝ)*h^2 - x| ≤ h^2 := by
    have a₁ := Int.floor_le (x*N^2)
    have a₂ := Int.lt_floor_add_one (x*N^2)
    have a₃ : (⌊x*N^2⌋:ℝ)*h^2 - x = ((⌊x*N^2⌋:ℝ) - x*N^2)/N^2 := by rw [hhN]; field_simp
    rw [a₃,abs_div,abs_of_pos hN₂,hhN]
    refine div_le_div_of_nonneg_right ?_ hN₂.le
    rw [abs_le]; constructor <;> linarith
  have hmeas : AEStronglyMeasurable F volume := by
    have a₁ : F = (fun n : ℤ => ((N^2:ℝ):ℂ)*(bump φ (h^2) ((n:ℝ)*h^2)*(W n:ℂ))) ∘
        fun x : ℝ => ⌊x*N^2⌋ := by rw [hF]; rfl
    rw [a₁]
    exact ((measurable_of_countable _).comp
      (Int.measurable_floor.comp (measurable_id.mul_const _))).aestronglyMeasurable
  have hpoint (x : ℝ) : ‖F x - first (first φ) x*(Φ x:ℂ)‖ ≤
      (4*(2*C₁+2*C₂)+C₃)*K*N^(-δ)*(1/(1+|x|)^2) := by
    obtain ⟨n,hn⟩ : ∃ n, n = ⌊x*N^2⌋ := ⟨_,rfl⟩
    obtain ⟨y,hy⟩ : ∃ y, y = (n:ℝ)*h^2 := ⟨_,rfl⟩
    have hyx : |y-x| ≤ h^2 := by rw [hy,hn]; exact hnear x
    have hny : (n:ℝ)/N^2 = y := by rw [hy,hhN]; ring
    obtain ⟨f,hf⟩ : ∃ f, f = first (first φ) := ⟨_,rfl⟩
    have hsplit : F x - f x*(Φ x:ℂ) =
        ((N^2:ℝ):ℂ)^2*(bump φ (h^2) y - (h^2:ℝ)^2*f y)*((W n/N^2:ℝ):ℂ) +
          f y*(((W n/N^2 - Φ y:ℝ)):ℂ) + f y*((Φ y - Φ x:ℝ):ℂ) + (f y - f x)*(Φ x:ℂ) := by
      rw [hF]
      simp only
      rw [← hn,← hy]
      have e₁ : ((N^2:ℝ):ℂ)*((h^2:ℝ):ℂ) = 1 := by
        rw [← Complex.ofReal_mul,hhN,mul_one_div_cancel hN₂.ne',Complex.ofReal_one]
      have e₂ : ((N^2:ℝ):ℂ) ≠ 0 := by exact_mod_cast hN₂.ne'
      have e₃ : ((N^2:ℝ):ℂ)^2*(((h^2:ℝ):ℂ)^2*f y) = f y := by
        rw [← mul_assoc,← mul_pow,e₁,one_pow,one_mul]
      have e₄ : ((W n/N^2:ℝ):ℂ) = (W n:ℂ)/((N^2:ℝ):ℂ) := Complex.ofReal_div _ _
      rw [mul_sub,e₃,Complex.ofReal_sub,Complex.ofReal_sub,e₄]
      generalize ((N^2:ℝ):ℂ) = M at e₂ ⊢
      field_simp
      ring
    rw [← hf,hsplit]
    obtain ⟨u,hu⟩ : ∃ u, u = 1+|y| := ⟨_,rfl⟩
    have hu₀ : 0 < u := by rw [hu]; positivity
    have hux : 1/u^2 ≤ 4*(1/(1+|x|)^2) := by
      have := weight_near (x := x) (y := y) hη hyx 2
      rw [← hu] at this
      calc _ ≤ _ := this
        _ = _ := by ring
    have t₁ : ‖((N^2:ℝ):ℂ)^2*(bump φ (h^2) y - (h^2:ℝ)^2*f y)*((W n/N^2:ℝ):ℂ)‖ ≤
        2*C₁*K*h*(1/u^2) := by
      have b₁ := h₁ h y hh₀.le hh₁
      have b₂ := hw n
      rw [← hy,← hu] at b₂
      rw [← hf,← hu] at b₁
      rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,
        Real.norm_of_nonneg hN₂.le,Real.norm_eq_abs]
      calc _ ≤ (N^2)^2*(C₁*h^5/u^(a+2))*(2*K*u^a) := by gcongr
        _ = 2*C₁*K*h*(N*h)^4*(1/u^2) := by rw [pow_add]; field_simp
        _ = _ := by rw [hNh,one_pow,mul_one]
    have b₀ := h₂ y
    rw [← hf,← hu] at b₀
    have t₂ : ‖f y*(((W n/N^2 - Φ y:ℝ)):ℂ)‖ ≤ C₂*K*N^(-δ)*(1/u^2) := by
      have b₂ := hW n
      rw [hny,← hu] at b₂
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      calc _ ≤ C₂/u^(a+2)*(K*u^a*N^(-δ)) := by gcongr
        _ = _ := by rw [pow_add]; field_simp
    have t₃ : ‖f y*((Φ y - Φ x:ℝ):ℂ)‖ ≤ C₂*K*h*(1/u^2) := by
      have b₂ := hosc y x (hyx.trans hη)
      have b₃ : Real.sqrt |y-x| ≤ h := by
        rw [show h = Real.sqrt (h^2) from (Real.sqrt_sq hh₀.le).symm]
        exact Real.sqrt_le_sqrt hyx
      have b₄ : 1/u^(a+2) ≤ 1/u^2 :=
        one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by rw [hu]; linarith [abs_nonneg y]) (by omega))
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      calc _ ≤ C₂/u^(a+2)*(K*h) := by gcongr; exact b₂.trans (by gcongr)
        _ = C₂*K*h*(1/u^(a+2)) := by ring
        _ ≤ _ := by gcongr
    have t₄ : ‖(f y - f x)*(Φ x:ℂ)‖ ≤ C₃*K*h*(1/(1+|x|)^2) := by
      have b₂ := h₃ (h^2) x y hη hyx
      rw [← hf] at b₂
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      calc _ ≤ C₃*h^2/(1+|x|)^(a+2)*(K*(1+|x|)^a) := by gcongr; exact hb x
        _ = C₃*K*(h*h)*(1/(1+|x|)^2) := by rw [pow_add]; field_simp
        _ ≤ C₃*K*(h*1)*(1/(1+|x|)^2) := by gcongr
        _ = _ := by rw [mul_one]
    calc _ ≤ 2*C₁*K*h*(1/u^2) + C₂*K*N^(-δ)*(1/u^2) + C₂*K*h*(1/u^2) +
          C₃*K*h*(1/(1+|x|)^2) :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add t₁ t₂)) t₃)) t₄)
      _ ≤ 2*C₁*K*N^(-δ)*(1/u^2) + C₂*K*N^(-δ)*(1/u^2) + C₂*K*N^(-δ)*(1/u^2) +
          C₃*K*N^(-δ)*(1/(1+|x|)^2) := by gcongr
      _ = (2*C₁+2*C₂)*K*N^(-δ)*(1/u^2) + C₃*K*N^(-δ)*(1/(1+|x|)^2) := by ring
      _ ≤ (2*C₁+2*C₂)*K*N^(-δ)*(4*(1/(1+|x|)^2)) + C₃*K*N^(-δ)*(1/(1+|x|)^2) := by gcongr
      _ = _ := by ring
  have hlim : Integrable fun x => first (first φ) x*(Φ x:ℂ) := by
    refine (hgi.const_mul (C₂*K)).mono' ((first (first φ)).continuous.mul
      (Complex.continuous_ofReal.comp hΦ)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    calc _ ≤ C₂/(1+|x|)^(a+2)*(K*(1+|x|)^a) := by gcongr; exacts [h₂ x,hb x]
      _ = _ := by rw [pow_add]; field_simp
  have hdiff : Integrable fun x => F x - first (first φ) x*(Φ x:ℂ) :=
    (hgi.const_mul _).mono' (hmeas.sub hlim.aestronglyMeasurable) (ae_of_all _ hpoint)
  have hFi : Integrable F := by
    have := hdiff.add hlim
    refine this.congr (ae_of_all _ fun x => ?_)
    simp
  have hsum : ∑' n : ℤ, φ ((n:ℝ)/N^2)*((W (n+1) + W (n-1) - 2*W n : ℝ):ℂ) = ∫ x, F x := by
    have e₁ := sum_parts φ (h := h^2) (by positivity) hη hw'
    have e₂ (n : ℤ) : (n:ℝ)/N^2 = (n:ℝ)*h^2 := by rw [hhN]; ring
    simp only [e₂]
    rw [e₁,hF]
    refine (integral_floor_scale (G := fun n : ℤ => bump φ (h^2) ((n:ℝ)*h^2)*(W n:ℂ)) hN₂ ?_).symm
    have e₃ : ((N^2:ℝ):ℂ) ≠ 0 := by exact_mod_cast hN₂.ne'
    rw [hF] at hFi
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr e₃) _).mp hFi
  rw [hsum,← integral_sub hFi hlim]
  refine (norm_integral_le_of_norm_le (hgi.const_mul _) (ae_of_all _ hpoint)).trans ?_
  rw [integral_const_mul,← hI]
  calc _ = (4*(2*C₁+2*C₂)+C₃)*I*(K*N^(-δ)) := by ring
    _ ≤ ((4*(2*C₁+2*C₂)+C₃)*I+1)*(K*N^(-δ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

end Kpz.ThermalPressure.Pulse
