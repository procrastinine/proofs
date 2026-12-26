import Kpz.ThermalPressure.HatSeries

/-!
# The Fourier series of a hat times a plane wave of real frequency

A plane wave `exp (i τ x)` whose frequency `τ` is not an integer is not a function on the
circle of length `2π`. After multiplication by a hat of half width `h ≤ π` it becomes a
continuous function, because the hat vanishes at the ends of the period. Its Fourier
coefficients are those of the hat at the shifted frequencies `n - τ`, so the series converges
absolutely, and truncation at `|n| ≤ L` with `L ≥ 2|τ|` costs at most a constant times
`1/(h (L+1))`.
-/

noncomputable section

open Real MeasureTheory intervalIntegral

namespace Kpz.ThermalPressure

variable {h τ : ℝ}

/-- The Fourier coefficients of the hat at a real frequency. -/
def waveCoeff (h ξ : ℝ) : ℝ := if ξ = 0 then h / (2*π) else (1 - Real.cos (ξ*h)) / (π*h*ξ^2)

lemma waveCoeff_nonneg (hh : 0 < h) (ξ : ℝ) : 0 ≤ waveCoeff h ξ := by
  unfold waveCoeff
  split
  · positivity
  · have : 0 ≤ 1 - Real.cos (ξ*h) := by linarith [Real.cos_le_one (ξ*h)]
    positivity

lemma waveCoeff_bound (hh : 0 < h) {ξ : ℝ} (hξ : ξ ≠ 0) :
    waveCoeff h ξ ≤ 2 / (π * h) * (1 / ξ^2) := by
  rw [waveCoeff,if_neg hξ]
  have hn' : (0:ℝ) < ξ^2 := by positivity
  have h₂ : 1 - Real.cos (ξ*h) ≤ 2 := by linarith [Real.neg_one_le_cos (ξ*h)]
  rw [div_le_iff₀ (by positivity)]
  field_simp
  nlinarith [Real.pi_pos]

lemma waveCoeff_le (hh : 0 < h) (ξ : ℝ) : waveCoeff h ξ ≤ h := by
  have hπ := Real.two_le_pi
  unfold waveCoeff
  split_ifs with hξ
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · have hn' : (0:ℝ) < ξ^2 := by positivity
    have h₁ := Real.one_sub_sq_div_two_le_cos (x := ξ*h)
    rw [div_le_iff₀ (by positivity)]
    have h₂ : 0 ≤ ξ^2 * h^2 := by positivity
    nlinarith

/-- The plane wave of frequency `τ` times the hat, on the period from `-π` to `π`. -/
def waveHat (h τ : ℝ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * τ * x) * ((max 0 (1 - |x|/h) : ℝ) : ℂ)

lemma waveHat_continuous : Continuous (waveHat h τ) := by
  unfold waveHat
  fun_prop

lemma waveHat_zero (hh : 0 < h) {x : ℝ} (hx : h ≤ |x|) : waveHat h τ x = 0 := by
  rw [waveHat,max_eq_left (by rw [sub_nonpos,le_div_iff₀ hh]; linarith),Complex.ofReal_zero,
    mul_zero]

/-- The plane wave times the hat, as a continuous function on the circle. -/
def twist (h τ : ℝ) (hh : 0 < h) (hπ : h ≤ π) : C(AddCircle (2*π), ℂ) where
  toFun := AddCircle.liftIco (2*π) (-π) (waveHat h τ)
  continuous_toFun := AddCircle.liftIco_continuous (by
    rw [show -π + 2*π = π by ring,waveHat_zero hh (by rw [abs_neg,abs_of_pos Real.pi_pos]; exact hπ),
      waveHat_zero hh (by rw [abs_of_pos Real.pi_pos]; exact hπ)]) waveHat_continuous.continuousOn

lemma twist_coe (hh : 0 < h) (hπ : h ≤ π) {x : ℝ} (hx : |x| ≤ π) :
    twist h τ hh hπ x = waveHat h τ x := by
  have hx' := abs_le.mp hx
  rcases hx'.2.eq_or_lt with he | hl
  · have h₁ : ((x : ℝ) : AddCircle (2*π)) = ((-π : ℝ) : AddCircle (2*π)) := by
      rw [he,← AddCircle.coe_add_period (2*π) (-π)]
      congr 1
      ring
    rw [h₁]
    change AddCircle.liftIco (2*π) (-π) (waveHat h τ) _ = _
    rw [AddCircle.liftIco_coe_apply ⟨le_rfl,by linarith [Real.pi_pos]⟩,
      waveHat_zero hh (by rw [abs_neg,abs_of_pos Real.pi_pos]; exact hπ),
      waveHat_zero hh (by rw [he,abs_of_pos Real.pi_pos]; exact hπ)]
  · have hm : x ∈ Set.Ico (-π) (-π + 2*π) := ⟨hx'.1,by rw [show -π + 2*π = π by ring]; exact hl⟩
    exact AddCircle.liftIco_coe_apply (f := waveHat h τ) hm

lemma wave_integral (hh : 0 < h) (hπ : h ≤ π) (n : ℤ) :
    ∫ x in (-π)..π, Complex.exp ((-(Complex.I * n)) * x) * waveHat h τ x =
      (∫ x in (-h)..0, Complex.exp ((-(Complex.I * ((n - τ : ℝ) : ℂ))) * x) * (1 + x/h)) +
        ∫ x in (0:ℝ)..h, Complex.exp ((-(Complex.I * ((n - τ : ℝ) : ℂ))) * x) * (1 - x/h) := by
  have hc : Continuous fun x : ℝ => Complex.exp ((-(Complex.I * n)) * x) * waveHat h τ x := by
    have := waveHat_continuous (h := h) (τ := τ)
    fun_prop
  have hi (a b : ℝ) := hc.intervalIntegrable (μ:=volume) a b
  have he (x : ℝ) : Complex.exp ((-(Complex.I * n)) * x) * Complex.exp (Complex.I * τ * x) =
      Complex.exp ((-(Complex.I * ((n - τ : ℝ) : ℂ))) * x) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [← integral_add_adjacent_intervals (hi (-π) (-h)) (hi (-h) π),
    ← integral_add_adjacent_intervals (hi (-h) 0) (hi 0 π),
    ← integral_add_adjacent_intervals (hi 0 h) (hi h π)]
  have h₁ : ∫ x in (-π)..(-h), Complex.exp ((-(Complex.I * n)) * x) * waveHat h τ x = 0 := by
    refine (integral_congr fun x hx => ?_).trans integral_zero
    rw [Set.uIcc_of_le (by linarith)] at hx
    rw [waveHat_zero hh (by rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.2]),mul_zero]
  have h₄ : ∫ x in h..π, Complex.exp ((-(Complex.I * n)) * x) * waveHat h τ x = 0 := by
    refine (integral_congr fun x hx => ?_).trans integral_zero
    rw [Set.uIcc_of_le hπ] at hx
    rw [waveHat_zero hh (by rw [abs_of_pos (by linarith [hx.1])]; exact hx.1),mul_zero]
  have h₂ : ∫ x in (-h)..0, Complex.exp ((-(Complex.I * n)) * x) * waveHat h τ x =
      ∫ x in (-h)..0, Complex.exp ((-(Complex.I * ((n - τ : ℝ) : ℂ))) * x) * (1 + x/h) := by
    refine integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    change Complex.exp _ * waveHat h τ x = _
    rw [waveHat,← mul_assoc,he,abs_of_nonpos hx.2,max_eq_right (by
      rw [sub_nonneg,div_le_one hh]; linarith [hx.1])]
    push_cast; ring
  have h₃ : ∫ x in (0:ℝ)..h, Complex.exp ((-(Complex.I * n)) * x) * waveHat h τ x =
      ∫ x in (0:ℝ)..h, Complex.exp ((-(Complex.I * ((n - τ : ℝ) : ℂ))) * x) * (1 - x/h) := by
    refine integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hh.le] at hx
    change Complex.exp _ * waveHat h τ x = _
    rw [waveHat,← mul_assoc,he,abs_of_nonneg hx.1,max_eq_right (by
      rw [sub_nonneg,div_le_one hh]; exact hx.2)]
    push_cast; ring
  rw [h₁,h₂,h₃,h₄,zero_add,add_zero]

theorem twist_coeff (hh : 0 < h) (hπ : h ≤ π) (n : ℤ) :
    fourierCoeff (twist h τ hh hπ) n = (waveCoeff h (n-τ) : ℂ) := by
  rw [fourierCoeff_eq_intervalIntegral (twist h τ hh hπ) n (-π),show -π + 2*π = π by ring]
  have he : ∫ x in (-π)..π, fourier (-n) (x : AddCircle (2*π)) • twist h τ hh hπ x =
      ∫ x in (-π)..π, Complex.exp ((-(Complex.I * n)) * x) * waveHat h τ x := by
    refine integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hx
    simp only [fourier_coe_apply,smul_eq_mul]
    rw [twist_coe hh hπ (abs_le.mpr ⟨hx.1,hx.2⟩)]
    congr 2
    push_cast
    field_simp
  rw [he,wave_integral hh hπ n]
  have hπ' : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hh' : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  generalize (n:ℝ) - τ = ξ
  by_cases hn : ξ = 0
  · rw [hn]
    have := hat_area hh
    simp only [Int.cast_zero] at this
    rw [Complex.ofReal_zero,this,waveCoeff,if_pos rfl,Complex.real_smul]
    push_cast
    field_simp
  · have hn' : (ξ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
    have hc : -(Complex.I * ξ) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero hn')
    rw [left_piece hc hh,right_piece hc hh,waveCoeff,if_neg hn,Complex.real_smul]
    have hcos : Complex.exp (-(-(Complex.I * ξ) * h)) + Complex.exp (-(Complex.I * ξ) * h) =
        2 * Complex.cos (ξ * h) := by
      rw [Complex.two_cos]
      congr 1 <;> congr 1 <;> ring
    have e₁ : (1:ℂ) / -(Complex.I * ξ) + (Complex.exp (-(-(Complex.I * ξ) * h)) - 1) /
        (h * (-(Complex.I * ξ))^2) + ((Complex.exp (-(Complex.I * ξ) * h) - 1) /
        (h * (-(Complex.I * ξ))^2) - 1 / -(Complex.I * ξ)) =
        (Complex.exp (-(-(Complex.I * ξ) * h)) + Complex.exp (-(Complex.I * ξ) * h) - 2) /
          (h * (-(Complex.I * ξ))^2) := by
      field_simp; ring
    rw [e₁,hcos]
    have hsq : (-(Complex.I * ξ))^2 = -(ξ:ℂ)^2 := by
      rw [neg_sq,mul_pow,Complex.I_sq]; ring
    rw [hsq]
    push_cast
    field_simp
    ring

/-- Beyond twice the frequency of the wave the coefficients decay like `1/n²`. -/
lemma waveCoeff_tail (hh : 0 < h) {n : ℤ} {L : ℕ} (hL : 2*|τ| ≤ L) (hn : (L:ℤ) < |n|) :
    waveCoeff h (n-τ) ≤ 8 / (π * h) * (1 / (n:ℝ)^2) := by
  have hn₁ : (L:ℝ) < |(n:ℝ)| := by exact_mod_cast hn
  have hn₀ : 0 < |(n:ℝ)| := (Nat.cast_nonneg L).trans_lt hn₁
  have h₁ : |(n:ℝ)|/2 ≤ |(n:ℝ)-τ| := by
    have := abs_sub_abs_le_abs_sub (n:ℝ) τ
    linarith
  have h₀ : 0 < |(n:ℝ)-τ| := by linarith
  refine (waveCoeff_bound hh (abs_pos.mp h₀)).trans ?_
  have h₂ : (n:ℝ)^2/4 ≤ ((n:ℝ)-τ)^2 := by
    rw [← sq_abs (n:ℝ),← sq_abs ((n:ℝ)-τ)]
    nlinarith
  have h₃ : 0 < (n:ℝ)^2 := by rw [← sq_abs]; positivity
  have h₄ : 1 / ((n:ℝ)-τ)^2 ≤ 4 * (1/(n:ℝ)^2) := by
    rw [mul_one_div,div_le_div_iff₀ (by linarith) h₃]
    linarith
  calc 2 / (π * h) * (1 / ((n:ℝ)-τ)^2) ≤ 2 / (π * h) * (4 * (1/(n:ℝ)^2)) := by gcongr
    _ = _ := by ring

lemma waveCoeff_summable (hh : 0 < h) : Summable fun n : ℤ => waveCoeff h (n-τ) := by
  set L := ⌈2*|τ|⌉₊
  have hL : 2*|τ| ≤ L := Nat.le_ceil _
  have hs : Summable fun n : ℤ => 8 / (π * h) * (1 / (n:ℝ)^2) +
      (if n ∈ Finset.Icc (-(L:ℤ)) L then h else 0) := by
    refine ((Real.summable_one_div_int_pow.mpr one_lt_two).mul_left _).add ?_
    exact summable_of_ne_finset_zero (s := Finset.Icc (-(L:ℤ)) L) fun n hn => by simp [hn]
  refine Summable.of_nonneg_of_le (fun n => waveCoeff_nonneg hh _) (fun n => ?_) hs
  by_cases hn : n ∈ Finset.Icc (-(L:ℤ)) L
  · rw [if_pos hn]
    exact (waveCoeff_le hh _).trans (le_add_of_nonneg_left (by positivity))
  · rw [if_neg hn,add_zero]
    refine waveCoeff_tail hh hL ?_
    simp only [Finset.mem_Icc,not_and_or,not_le] at hn
    rw [lt_abs]
    omega

/-- The plane wave times the hat is the sum of its Fourier series at every point. -/
theorem twist_series (hh : 0 < h) (hπ : h ≤ π) (y : AddCircle (2*π)) :
    HasSum (fun n : ℤ => (waveCoeff h (n-τ) : ℂ) * fourier n y) (twist h τ hh hπ y) := by
  have hs : Summable (fourierCoeff (twist h τ hh hπ)) := by
    have := (waveCoeff_summable (τ := τ) hh).map (Complex.ofRealCLM : ℝ →L[ℝ] ℂ)
      Complex.ofRealCLM.continuous
    convert this using 1
    funext n
    rw [twist_coeff hh hπ n]
    rfl
  have h₁ := has_pointwise_sum_fourier_series_of_summable hs y
  simp only [twist_coeff hh hπ,smul_eq_mul] at h₁
  exact h₁

/-- Truncating the Fourier series of the plane wave times the hat at `|n| ≤ L`, for `L` at least
twice the frequency, costs at most `32/(π h (L+1))` uniformly. -/
theorem twist_truncate (hh : 0 < h) (hπ : h ≤ π) {L : ℕ} (hL : 2*|τ| ≤ L) (y : AddCircle (2*π)) :
    ‖twist h τ hh hπ y - ∑ n ∈ Finset.Icc (-(L:ℤ)) L, (waveCoeff h (n-τ) : ℂ) * fourier n y‖ ≤
      8 / (π * h) * ((4:ℝ)/((L:ℝ)+1)) := by
  set S := Finset.Icc (-(L:ℤ)) L
  set f : ℤ → ℂ := fun n => (waveCoeff h (n-τ) : ℂ) * fourier n y
  have hs := twist_series (τ := τ) hh hπ y
  set g : ℤ → ℂ := fun n => if n ∈ S then 0 else f n
  have hfin : HasSum (fun n => if n ∈ S then f n else 0) (∑ n ∈ S, f n) := by
    have := hasSum_sum_of_ne_finset_zero (L:=SummationFilter.unconditional ℤ) (s:=S)
      (f:=fun n => if n ∈ S then f n else 0) (fun n hn => by simp [hn])
    simpa [Finset.sum_ite_mem] using this
  have hg : HasSum g (twist h τ hh hπ y - ∑ n ∈ S, f n) := by
    have := hs.sub hfin
    convert this using 1
    funext n
    simp only [g,f]
    split <;> simp
  rw [← hg.tsum_eq]
  have hmem (n : ℤ) : n ∈ S ↔ |n| ≤ L := by
    simp only [S,Finset.mem_Icc,abs_le]
  have hb (n : ℤ) : ‖g n‖ ≤ 8 / (π * h) * (if (L:ℤ) < |n| then 1/((n:ℝ))^2 else 0) := by
    simp only [g]
    by_cases hn : n ∈ S
    · rw [if_pos hn,norm_zero,if_neg (by rw [hmem] at hn; omega),mul_zero]
    · have hn' : (L:ℤ) < |n| := by rw [hmem] at hn; omega
      rw [if_neg hn,if_pos hn']
      simp only [f,norm_mul,fourier_norm_apply,mul_one,Complex.norm_real,Real.norm_eq_abs]
      rw [abs_of_nonneg (waveCoeff_nonneg hh _)]
      exact waveCoeff_tail hh hL hn'
  have hsum : Summable fun n : ℤ => 8 / (π * h) * (if (L:ℤ) < |n| then 1/((n:ℝ))^2 else 0) := by
    refine ((Real.summable_one_div_int_pow.mpr one_lt_two).mul_left (8/(π*h))).of_nonneg_of_le
      (fun n => by split <;> positivity) fun n => ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    split <;> simp; positivity
  have hgs : Summable fun n => ‖g n‖ := hsum.of_nonneg_of_le (fun n => norm_nonneg _) hb
  refine (norm_tsum_le_tsum_norm hgs).trans ((hgs.tsum_le_tsum hb hsum).trans ?_)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (int_tail L) (by positivity)

/-- The total weight of the truncated series. -/
lemma waveCoeff_sum (hh : 0 < h) (L : ℕ) :
    ∑ n ∈ Finset.Icc (-(L:ℤ)) L, ‖(waveCoeff h (n-τ) : ℂ)‖ ≤ (2*L+1)*h := by
  have h₁ : ∀ n ∈ Finset.Icc (-(L:ℤ)) L, ‖(waveCoeff h (n-τ) : ℂ)‖ ≤ h := fun n _ => by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (waveCoeff_nonneg hh _)]
    exact waveCoeff_le hh _
  refine (Finset.sum_le_sum h₁).trans (le_of_eq ?_)
  have h₂ : ((L:ℤ) + 1 - -(L:ℤ)).toNat = 2*L+1 := by omega
  rw [Finset.sum_const,Int.card_Icc,h₂,nsmul_eq_mul]
  push_cast
  ring

end Kpz.ThermalPressure
