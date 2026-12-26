import Kpz.ThermalOrder.Density

/-!
# The powers from the response at two times

An inequality between the current response at a long time and the response at a shorter time determines a lower bound by a power of the time. The shorter time can be chosen freely. One choice gives a bound
at all long times, another one gives a larger power along a sequence of times.
-/

noncomputable section
namespace Kpz.ThermalTransport
open Filter MeasureTheory Set
open scoped Topology

/-- The inequality between the current responses at two times `w ≤ T`. -/
def Spectrum.Growing (X : Spectrum) : Prop := ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ w : ℕ, T ≤ (w:ℝ)^2 → C*w ≤ T →
  T^3 ≤ C*(((w:ℝ)+T^2*(X.diffusivity w+1)/(w:ℝ)^2)*((∫ s in (0:ℝ)..2*T, X.variance 0 s)+T))

/-- The contradiction for a response that is smaller than a multiple of the fifth root of the time. -/
theorem fifth_arithmetic {C z w D D' : ℝ} (hC : 1 ≤ C) (hz : 48*C < z) (hw : z^4 ≤ w) (hw' : w ≤ 2*z^4) (hD : 0 ≤ D) (hD' : 0 ≤ D') (hc : D ≤ z/(384*C)) (hm : w*D' ≤ z^5*D)
    (h : (z^5/2)^3 ≤ C*((w+(z^5/2)^2*(D'+1)/w^2)*(8*(z^5)^2*D+z^5/2))) : False := by
  have hC₀ : 0 < C := by linarith
  have hz₁ : 1 ≤ z := by linarith
  have hz₀ : 0 < z := by linarith
  have hz₄ : 0 < z^4 := by positivity
  have hw₀ : 0 < w := hz₄.trans_le hw
  have hDz : D ≤ z := hc.trans (div_le_self hz₀.le (by linarith))
  have h₁ : D' ≤ z^2 := by
    have k : z^4*D' ≤ z^4*z^2 := by
      calc _ ≤ w*D' := mul_le_mul_of_nonneg_right hw hD'
        _ ≤ z^5*D := hm
        _ ≤ z^5*z := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left k hz₄
  have h₂ : (z^5/2)^2*(D'+1)/w^2 ≤ z^4 := by
    rw [div_le_iff₀ (by positivity)]
    have k₁ : (1:ℝ) ≤ z^2 := one_le_pow₀ hz₁
    calc _ ≤ (z^5/2)^2*(2*z^2) := by gcongr; linarith
      _ ≤ z^4*(z^4)^2 := by nlinarith [show 0 ≤ z^12 by positivity]
      _ ≤ _ := by gcongr
  have h₃ : 8*(z^5)^2*D+z^5/2 ≤ 8*(z^5)^2*(z/(384*C))+z^5 := by
    have : 0 < z^5 := by positivity
    have : 8*(z^5)^2*D ≤ 8*(z^5)^2*(z/(384*C)) := by gcongr
    linarith
  have h₄ : (z^5/2)^3 ≤ C*(3*z^4*(8*(z^5)^2*(z/(384*C))+z^5)) := h.trans (by gcongr; linarith)
  have h₅ : C*(3*z^4*(8*(z^5)^2*(z/(384*C))+z^5)) = z^15/16+3*C*z^9 := by field_simp; ring
  rw [h₅] at h₄
  have h₆ : z^9*z^6 ≤ z^9*(48*C) := by nlinarith
  have h₇ := le_of_mul_le_mul_left h₆ (by positivity)
  have h₈ : z ≤ z^6 := le_self_pow₀ hz₁ (by norm_num)
  linarith

/-- The current response grows at least as the fifth root of the time. -/
theorem Spectrum.Growing.fifth {X : Spectrum} (h : X.Growing) : ∃ a : ℝ, 0 < a ∧ ∀ᶠ T : ℝ in atTop, a*T^(1/5:ℝ) ≤ X.diffusivity T := by
  obtain ⟨C,hC,h⟩ := h
  have hC₀ : 0 < C := by linarith
  have hhalf : Tendsto (fun T : ℝ => T/2) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  have hroot := (tendsto_rpow_atTop (show (0:ℝ) < 1/5 by norm_num)).eventually_gt_atTop (48*C)
  refine ⟨1/(384*C),by positivity,?_⟩
  filter_upwards [hhalf.eventually h,hroot,eventually_gt_atTop 0] with T hT hz hT₀
  by_contra hcon
  let z := T^(1/5:ℝ)
  have hz₅ : z^5 = T := by rw [← Real.rpow_natCast,← Real.rpow_mul hT₀.le]; norm_num
  have hz₁ : 1 ≤ z := by linarith
  have hz₄ : (1:ℝ) ≤ z^4 := one_le_pow₀ hz₁
  let w := ⌈z^4⌉₊
  have hw : z^4 ≤ w := Nat.le_ceil _
  have hw' : (w:ℝ) ≤ 2*z^4 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ z^4 by positivity)
    change (w:ℝ) < _ at this
    linarith
  have hw₀ : (0:ℝ) < w := by linarith
  have hwT : (w:ℝ) ≤ T := by
    rw [← hz₅]
    refine hw'.trans ?_
    calc 2*z^4 ≤ z*z^4 := by gcongr; linarith
      _ = _ := by ring
  have h₁ := hT w (by
    calc T/2 ≤ T := by linarith
      _ = z^5 := hz₅.symm
      _ ≤ z^8 := pow_le_pow_right₀ hz₁ (by norm_num)
      _ = (z^4)^2 := by ring
      _ ≤ _ := by gcongr) (by
    rw [← hz₅]
    calc C*w ≤ C*(2*z^4) := by gcongr
      _ ≤ z^5/2 := by nlinarith)
  rw [show 2*(T/2) = T by ring] at h₁
  have h₂ := X.variance_diffusivity hT₀
  have h₃ := X.diffusivity_mono hw₀ hwT
  refine fifth_arithmetic hC hz hw hw' (X.diffusivity_nonneg hT₀) (X.diffusivity_nonneg hw₀) (D:=X.diffusivity T) ?_ (by rw [hz₅]; exact h₃) ?_
  · refine (not_le.mp hcon).le.trans_eq ?_
    change 1/(384*C)*z = _
    ring
  · rw [hz₅]
    refine h₁.trans ?_
    have : 0 ≤ (w:ℝ)+(T/2)^2*(X.diffusivity w+1)/(w:ℝ)^2 := by
      have := X.diffusivity_nonneg hw₀
      positivity
    gcongr

/-- The contradiction for responses at two times that are smaller than a multiple of the fourth root of the longer time. -/
theorem quarter_arithmetic {C z w D D' : ℝ} (hC : 1 ≤ C) (hz : 48*C < z) (hw : z^3 ≤ w) (hw' : w ≤ 2*z^3) (hD' : 0 ≤ D') (hc : D ≤ z/(384*C)) (hc' : D' ≤ z/(384*C))
    (h : (z^4/2)^3 ≤ C*((w+(z^4/2)^2*(D'+1)/w^2)*(8*(z^4)^2*D+z^4/2))) (hp : 0 ≤ 8*(z^4)^2*D+z^4/2) : False := by
  have hC₀ : 0 < C := by linarith
  have hz₁ : 1 ≤ z := by linarith
  have hz₀ : 0 < z := by linarith
  have hw₀ : 0 < w := lt_of_lt_of_le (by positivity) hw
  have h₁ : D' ≤ z := hc'.trans (div_le_self hz₀.le (by linarith))
  have h₂ : (z^4/2)^2*(D'+1)/w^2 ≤ z^3 := by
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ (z^4/2)^2*(2*z) := by gcongr; linarith
      _ ≤ z^3*(z^3)^2 := by nlinarith [show 0 ≤ z^9 by positivity]
      _ ≤ _ := by gcongr
  have h₃ : 8*(z^4)^2*D+z^4/2 ≤ 8*(z^4)^2*(z/(384*C))+z^4 := by
    have : 0 < z^4 := by positivity
    have : 8*(z^4)^2*D ≤ 8*(z^4)^2*(z/(384*C)) := by gcongr
    linarith
  have h₄ : (z^4/2)^3 ≤ C*(3*z^3*(8*(z^4)^2*(z/(384*C))+z^4)) := h.trans (by gcongr; linarith)
  have h₅ : C*(3*z^3*(8*(z^4)^2*(z/(384*C))+z^4)) = z^12/16+3*C*z^7 := by field_simp; ring
  rw [h₅] at h₄
  have h₆ : z^7*z^5 ≤ z^7*(48*C) := by nlinarith
  have h₇ := le_of_mul_le_mul_left h₆ (by positivity)
  have h₈ : z ≤ z^5 := le_self_pow₀ hz₁ (by norm_num)
  linarith

/-- Up to every long time `T` the current response reaches a multiple of the fourth root of `T`. -/
theorem Spectrum.Growing.window {X : Spectrum} (h : X.Growing) : ∃ a : ℝ, 0 < a ∧ ∀ᶠ T : ℝ in atTop, ∃ t : ℝ, 1 ≤ t ∧ t ≤ T ∧ a*T^(1/4:ℝ) ≤ X.diffusivity t := by
  obtain ⟨C,hC,h⟩ := h
  have hC₀ : 0 < C := by linarith
  have hhalf : Tendsto (fun T : ℝ => T/2) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  have hroot := (tendsto_rpow_atTop (show (0:ℝ) < 1/4 by norm_num)).eventually_gt_atTop (48*C)
  refine ⟨1/(384*C),by positivity,?_⟩
  filter_upwards [hhalf.eventually h,hroot,eventually_ge_atTop 1] with T hT hz hT₁
  have hT₀ : 0 < T := by linarith
  by_contra! hcon
  let z := T^(1/4:ℝ)
  have hz₄ : z^4 = T := by rw [← Real.rpow_natCast,← Real.rpow_mul hT₀.le]; norm_num
  have hz₁ : 1 ≤ z := by linarith
  have hz₃ : (1:ℝ) ≤ z^3 := one_le_pow₀ hz₁
  let w := ⌈z^3⌉₊
  have hw : z^3 ≤ w := Nat.le_ceil _
  have hw' : (w:ℝ) ≤ 2*z^3 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ z^3 by positivity)
    change (w:ℝ) < _ at this
    linarith
  have hw₁ : (1:ℝ) ≤ w := by linarith
  have hw₀ : (0:ℝ) < w := by linarith
  have hwT : (w:ℝ) ≤ T := by
    rw [← hz₄]
    refine hw'.trans ?_
    calc 2*z^3 ≤ z*z^3 := by gcongr; linarith
      _ = _ := by ring
  have h₁ := hT w (by
    calc T/2 ≤ T := by linarith
      _ = z^4 := hz₄.symm
      _ ≤ z^6 := pow_le_pow_right₀ hz₁ (by norm_num)
      _ = (z^3)^2 := by ring
      _ ≤ _ := by gcongr) (by
    rw [← hz₄]
    calc C*w ≤ C*(2*z^3) := by gcongr
      _ ≤ z^4/2 := by nlinarith)
  rw [show 2*(T/2) = T by ring] at h₁
  have h₂ := X.variance_diffusivity hT₀
  have hD := X.diffusivity_nonneg hT₀
  have hD' := X.diffusivity_nonneg hw₀
  have e : 1/(384*C)*z = z/(384*C) := by ring
  refine quarter_arithmetic hC hz hw hw' hD' (D:=X.diffusivity T) ((hcon T hT₁ le_rfl).le.trans_eq e) ((hcon w hw₁ hwT).le.trans_eq e) ?_ (by positivity)
  rw [hz₄]
  refine h₁.trans ?_
  have : 0 ≤ (w:ℝ)+(T/2)^2*(X.diffusivity w+1)/(w:ℝ)^2 := by positivity
  gcongr

/-- The mean variance is comparable to the current response. -/
theorem variance_lower : ∃ c : ℝ, 0 < c ∧ ∀ (X : Spectrum) (T : ℝ), 0 < T → c*T^2*X.diffusivity T ≤ ∫ t in (0:ℝ)..T, X.variance 0 t := by
  obtain ⟨c,hc,h⟩ := Spectrum.variance_subset (e:=1) one_pos
  refine ⟨c,hc,fun X T hT => ?_⟩
  rw [intervalIntegral.integral_of_le hT.le,← integral_Icc_eq_integral_Ioc]
  exact h X T _ hT measurableSet_Icc subset_rfl (by rw [Real.volume_real_Icc_of_le hT.le]; linarith)

/-- Spectra with equal variances have comparable current responses. -/
theorem diffusivity_compare : ∃ C : ℝ, 0 < C ∧ ∀ X Y : Spectrum, (∀ t, X.variance 0 t = Y.variance 0 t) → ∀ T : ℝ, 0 < T → X.diffusivity T ≤ C*Y.diffusivity T := by
  obtain ⟨c,hc,h⟩ := variance_lower
  refine ⟨8/c,by positivity,fun X Y hXY T hT => ?_⟩
  have h₁ := h X T hT
  simp_rw [hXY] at h₁
  have h₂ := h₁.trans (Y.variance_diffusivity hT)
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  refine le_of_mul_le_mul_left ?_ (show 0 < T^2 by positivity)
  linarith

/-- The power `√3-1` of the shorter time. -/
theorem root_powers {T w : ℝ} (hT : 1 ≤ T) (hw : T^(√3-1) ≤ w) : T^2*(w^(2-√3)/w^2) ≤ T^(√3-1) ∧ T^2/w^2 ≤ T^(√3-1) := by
  have hT₀ : 0 < T := by linarith
  have h₃ : √3^2 = 3 := Real.sq_sqrt (by norm_num)
  have h₁ : (5/3:ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have hs : 0 < T^(√3-1) := Real.rpow_pos_of_pos hT₀ _
  have hw₀ : 0 < w := hs.trans_le hw
  constructor
  · have e : w^(2-√3)/w^2 = w^(-√3) := by rw [← Real.rpow_natCast,← Real.rpow_sub hw₀]; congr 1; push_cast; ring
    have k : w^(-√3) ≤ (T^(√3-1))^(-√3) := Real.rpow_le_rpow_of_nonpos hs hw (by linarith)
    rw [e]
    calc _ ≤ T^2*(T^(√3-1))^(-√3) := by gcongr
      _ = _ := by
        rw [← Real.rpow_mul hT₀.le,← Real.rpow_natCast,← Real.rpow_add hT₀]
        congr 1
        push_cast
        nlinarith
  · calc _ ≤ T^2/(T^(√3-1))^2 := by gcongr
      _ = T^(2-2*(√3-1)) := by rw [← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul hT₀.le,← Real.rpow_sub hT₀]; congr 1; push_cast; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hT (by linarith)

/-- Along a sequence of times the variance grows at least as the power `3-√3` of the time. -/
theorem Spectrum.Growing.frequent {X : Spectrum} (h : X.Growing) : ∃ a : ℝ, 0 < a ∧ ∃ᶠ t : ℝ in atTop, a*t^(3-√3) ≤ X.variance 0 t := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨c,hc,hlow⟩ := variance_lower
  have hC₀ : 0 < C := by linarith
  let a := min c (1/(90*C))
  have ha : 0 < a := lt_min hc (by positivity)
  have hac : a ≤ c := min_le_left _ _
  have haC : 90*C*a ≤ 1 := by
    have : a ≤ 1/(90*C) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity),mul_comm] at this
  refine ⟨a,ha,fun hcon => ?_⟩
  obtain ⟨t₀,ht₀⟩ := eventually_atTop.mp (hcon.and (eventually_ge_atTop 1))
  have ht₁ : 1 ≤ t₀ := (ht₀ t₀ le_rfl).2
  have h₃ : √3^2 = 3 := Real.sq_sqrt (by norm_num)
  have hr₁ : (5/3:ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have hr₂ : √3 ≤ 7/4 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  let g := 3-√3
  have hg : 0 < g := by simp only [g]; linarith
  have hcont : Continuous (X.variance 0) := X.variance_time
  let M := ∫ t in (0:ℝ)..t₀, X.variance 0 t
  have hM : 0 ≤ M := intervalIntegral.integral_nonneg (by linarith) fun s _ => X.variance_nonneg 0 s
  have hup (T : ℝ) (hT : t₀ ≤ T) : ∫ t in (0:ℝ)..T, X.variance 0 t ≤ M+a*(T*T^g) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 t₀) (hcont.intervalIntegrable t₀ T)]
    refine add_le_add le_rfl ?_
    have hTg : 0 ≤ a*T^g := mul_nonneg ha.le (Real.rpow_nonneg (by linarith) _)
    calc _ ≤ ∫ _t in t₀..T, a*T^g := intervalIntegral.integral_mono_on hT (hcont.intervalIntegrable _ _) intervalIntegrable_const fun s hs =>
          (not_le.mp (ht₀ s hs.1).1).le.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith [hs.1]) hs.2 hg.le) ha.le)
      _ = (T-t₀)*(a*T^g) := by rw [intervalIntegral.integral_const,smul_eq_mul]
      _ ≤ T*(a*T^g) := mul_le_mul_of_nonneg_right (by linarith) hTg
      _ = _ := by ring
  have hs : 0 < √3-1 := by linarith
  have e₁ := (tendsto_rpow_atTop hs).eventually_ge_atTop (t₀+M/c+1)
  have e₂ := (tendsto_rpow_atTop hg).eventually_ge_atTop (2/a)
  have e₃ := (tendsto_rpow_atTop (show 0 < 2-√3 by linarith)).eventually_ge_atTop (2*C)
  obtain ⟨T,hT,e₁,e₂,e₃,hT₁⟩ := (h.and (e₁.and (e₂.and (e₃.and (eventually_ge_atTop (t₀+M+1)))))).exists
  have hT₀ : 0 < T := by linarith
  have hT₂ : 1 ≤ T := by linarith
  let W := T^(√3-1)
  have hMc : 0 ≤ M/c := by positivity
  have hW : 1 ≤ W := by linarith
  let w := ⌈W⌉₊
  have hw : W ≤ w := Nat.le_ceil _
  have hw' : (w:ℝ) ≤ 2*W := by
    have := Nat.ceil_lt_add_one (show 0 ≤ W by linarith)
    change (w:ℝ) < _ at this
    linarith
  have hw₁ : (1:ℝ) ≤ w := by linarith
  have hw₀ : (0:ℝ) < w := by linarith
  have hTW : T ≤ W^2 := by
    calc T = T^(1:ℝ) := (Real.rpow_one T).symm
      _ ≤ T^((√3-1)*2) := Real.rpow_le_rpow_of_exponent_le hT₂ (by linarith)
      _ = _ := by rw [Real.rpow_mul hT₀.le,Real.rpow_two]
  have hCW : C*w ≤ T := by
    calc _ ≤ C*(2*W) := by gcongr
      _ = 2*C*W := by ring
      _ ≤ T^(2-√3)*W := by gcongr
      _ = T := by rw [← Real.rpow_add hT₀,show 2-√3+(√3-1) = 1 by ring,Real.rpow_one]
  have h₁ := hT w (hTW.trans (by gcongr)) hCW
  obtain ⟨p₁,p₂⟩ := root_powers hT₂ hw
  have hD : X.diffusivity w ≤ 1+(w:ℝ)^(2-√3) := by
    have k₁ := (hlow X w hw₀).trans (hup w (by linarith))
    have k₂ : M ≤ c*(w:ℝ)^2 := by
      have : M/c ≤ (w:ℝ)^2 := by nlinarith
      rwa [div_le_iff₀ hc,mul_comm] at this
    have k₃ : (w:ℝ)*(w:ℝ)^g = (w:ℝ)^2*(w:ℝ)^(2-√3) := by
      rw [← Real.rpow_natCast,← Real.rpow_add hw₀]
      nth_rewrite 1 [← Real.rpow_one (w:ℝ)]
      rw [← Real.rpow_add hw₀]
      congr 1
      simp only [g]
      push_cast
      ring
    have k₄ : 0 ≤ (w:ℝ)^2*(w:ℝ)^(2-√3) := by positivity
    rw [k₃] at k₁
    refine le_of_mul_le_mul_left ?_ (show 0 < c*(w:ℝ)^2 by positivity)
    calc _ ≤ _ := k₁
      _ ≤ c*(w:ℝ)^2+c*((w:ℝ)^2*(w:ℝ)^(2-√3)) := by gcongr
      _ = _ := by ring
  have h₂ : (w:ℝ)+T^2*(X.diffusivity w+1)/(w:ℝ)^2 ≤ 5*W := by
    calc _ ≤ 2*W+T^2*((1+(w:ℝ)^(2-√3))+1)/(w:ℝ)^2 := by gcongr
      _ = 2*W+(2*(T^2/(w:ℝ)^2)+T^2*((w:ℝ)^(2-√3)/(w:ℝ)^2)) := by ring
      _ ≤ 2*W+(2*W+W) := by gcongr
      _ = _ := by ring
  have hTg : 2 ≤ a*T^g := by
    have := mul_le_mul_of_nonneg_left e₂ ha.le
    rwa [mul_div_cancel₀ _ ha.ne'] at this
  have h₄ : (∫ t in (0:ℝ)..2*T, X.variance 0 t)+T ≤ 9*(a*(T*T^g)) := by
    have k₁ := hup (2*T) (by linarith)
    have k₂ : 2*T*(2*T)^g ≤ 8*(T*T^g) := by
      rw [Real.mul_rpow (by norm_num) hT₀.le]
      have : (2:ℝ)^g ≤ 2^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simp only [g]; linarith)
      have k₃ : (2:ℝ)^(2:ℝ) = 4 := by norm_num
      rw [k₃] at this
      have k₄ : 0 ≤ T*T^g := by positivity
      calc _ = 2*2^g*(T*T^g) := by ring
        _ ≤ 2*4*(T*T^g) := by gcongr
        _ = _ := by ring
    have k₅ : 2*T ≤ a*(T*T^g) := by
      calc _ ≤ (a*T^g)*T := by gcongr
        _ = _ := by ring
    have k₆ : a*(2*T*(2*T)^g) ≤ a*(8*(T*T^g)) := by gcongr
    linarith
  have h₅ : T^3 ≤ 45*C*a*T^3 := by
    have k₁ : W*(T*T^g) = T^3 := by
      rw [← Real.rpow_natCast]
      nth_rewrite 1 [← Real.rpow_one T]
      simp only [W]
      rw [Real.rpow_one,← mul_assoc]
      nth_rewrite 2 [← Real.rpow_one T]
      rw [← Real.rpow_add hT₀,← Real.rpow_add hT₀]
      congr 1
      simp only [g]
      push_cast
      ring
    have k₂ : 0 ≤ (∫ t in (0:ℝ)..2*T, X.variance 0 t)+T := add_nonneg (intervalIntegral.integral_nonneg (by linarith) fun s _ => X.variance_nonneg 0 s) hT₀.le
    calc _ ≤ C*(5*W*(9*(a*(T*T^g)))) := h₁.trans (by gcongr)
      _ = 45*C*a*(W*(T*T^g)) := by ring
      _ = _ := by rw [k₁]
  have h₆ : 0 < T^3 := by positivity
  nlinarith

end Kpz.ThermalTransport
