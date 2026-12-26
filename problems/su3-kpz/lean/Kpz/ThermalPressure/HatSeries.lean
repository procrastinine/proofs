import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.PSeries

/-!
# The Fourier series of a hat on the circle

A hat of half width `h ≤ π` on the circle of length `2π` has the Fourier
coefficients `(1 - cos (n h)) / (π h n²)`. They are nonnegative and
summable, so the Fourier series converges absolutely at every point.
-/

noncomputable section

open Real MeasureTheory intervalIntegral

namespace Kpz.ThermalPressure

section Pieces

/-- An antiderivative of `exp (c x) (1 - x/h)`. -/
lemma right_piece {c : ℂ} (hc : c ≠ 0) {h : ℝ} (hh : 0 < h) :
    ∫ x in (0:ℝ)..h, Complex.exp (c * x) * (1 - x/h) =
      (Complex.exp (c * h) - 1) / (h * c^2) - 1 / c := by
  have hh' : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  let G : ℝ → ℂ := fun x => Complex.exp (c * x) * (1 - x/h) / c + Complex.exp (c * x) / (h * c^2)
  have hG (x : ℝ) : HasDerivAt G (Complex.exp (c * x) * (1 - x/h)) x := by
    have he : HasDerivAt (fun y : ℝ => Complex.exp (c * y)) (Complex.exp (c * x) * c) x := by
      have := ((hasDerivAt_id (x:ℂ)).const_mul c).cexp.comp_ofReal
      simpa using this
    have hl : HasDerivAt (fun y : ℝ => (1:ℂ) - (y:ℂ)/h) (-(1/h)) x := by
      have := ((hasDerivAt_id (x:ℂ)).div_const (h:ℂ)).const_sub 1 |>.comp_ofReal
      simpa using this
    have := ((he.mul hl).div_const c).add (he.div_const (h * c^2))
    convert this using 1
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => hG x)]
  · simp only [G]
    push_cast
    simp only [mul_zero,Complex.exp_zero]
    field_simp
    ring
  · exact (by fun_prop : Continuous fun x : ℝ => Complex.exp (c * x) * (1 - x/h)).intervalIntegrable _ _

/-- An antiderivative of `exp (c x) (1 + x/h)`. -/
lemma left_piece {c : ℂ} (hc : c ≠ 0) {h : ℝ} (hh : 0 < h) :
    ∫ x in (-h)..0, Complex.exp (c * x) * (1 + x/h) =
      1 / c + (Complex.exp (-(c * h)) - 1) / (h * c^2) := by
  have hh' : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  let G : ℝ → ℂ := fun x => Complex.exp (c * x) * (1 + x/h) / c - Complex.exp (c * x) / (h * c^2)
  have hG (x : ℝ) : HasDerivAt G (Complex.exp (c * x) * (1 + x/h)) x := by
    have he : HasDerivAt (fun y : ℝ => Complex.exp (c * y)) (Complex.exp (c * x) * c) x := by
      have := ((hasDerivAt_id (x:ℂ)).const_mul c).cexp.comp_ofReal
      simpa using this
    have hl : HasDerivAt (fun y : ℝ => (1:ℂ) + (y:ℂ)/h) (1/h) x := by
      have := ((hasDerivAt_id (x:ℂ)).div_const (h:ℂ)).const_add 1 |>.comp_ofReal
      simpa using this
    have := ((he.mul hl).div_const c).sub (he.div_const (h * c^2))
    convert this using 1
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => hG x)]
  · simp only [G]
    push_cast
    rw [show c * -(h:ℂ) = -(c * h) by ring]
    simp only [mul_zero,Complex.exp_zero]
    field_simp
    ring
  · exact (by fun_prop : Continuous fun x : ℝ => Complex.exp (c * x) * (1 + x/h)).intervalIntegrable _ _

end Pieces

section Hat
variable {h : ℝ}

instance : Fact (0 < 2 * π) := ⟨by positivity⟩

/-- A hat of half width `h` centred at zero, on the circle of length `2π`. -/
def hat (h : ℝ) : C(AddCircle (2*π), ℂ) where
  toFun y := ((max 0 (1 - ‖y‖/h) : ℝ) : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp
    (continuous_const.max (continuous_const.sub (continuous_norm.div_const h)))

lemma hat_coe {x : ℝ} (hx : |x| ≤ π) : hat h x = ((max 0 (1 - |x|/h) : ℝ) : ℂ) := by
  have hn : ‖(x : AddCircle (2*π))‖ = |x| := by
    rw [AddCircle.norm_coe_eq_abs_iff _ (by positivity)]
    rw [abs_of_pos (by positivity : (0:ℝ) < 2*π)]
    linarith
  change ((max 0 (1 - ‖(x : AddCircle (2*π))‖/h) : ℝ) : ℂ) = _
  rw [hn]

/-- The Fourier coefficients of the hat. -/
def hatCoeff (h : ℝ) (n : ℤ) : ℝ := if n = 0 then h / (2*π) else (1 - Real.cos (n*h)) / (π*h*n^2)

lemma hat_integral (hh : 0 < h) (hπ : h ≤ π) (n : ℤ) :
    ∫ x in (-π)..π, Complex.exp ((-(Complex.I * n)) * x) * hat h x =
      (∫ x in (-h)..0, Complex.exp ((-(Complex.I * n)) * x) * (1 + x/h)) +
        ∫ x in (0:ℝ)..h, Complex.exp ((-(Complex.I * n)) * x) * (1 - x/h) := by
  have hc : Continuous fun x : ℝ => Complex.exp ((-(Complex.I * n)) * x) * hat h x := by
    have : Continuous fun x : ℝ => hat h x := (hat h).continuous.comp continuous_quotient_mk'
    fun_prop
  have hi (a b : ℝ) := hc.intervalIntegrable (μ:=volume) a b
  rw [← integral_add_adjacent_intervals (hi (-π) (-h)) (hi (-h) π),
    ← integral_add_adjacent_intervals (hi (-h) 0) (hi 0 π),
    ← integral_add_adjacent_intervals (hi 0 h) (hi h π)]
  have h₁ : ∫ x in (-π)..(-h), Complex.exp ((-(Complex.I * n)) * x) * hat h x = 0 := by
    refine (integral_congr fun x hx => ?_).trans integral_zero
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hx' : |x| ≤ π := abs_le.mpr ⟨hx.1,by linarith [hx.2]⟩
    rw [hat_coe hx',max_eq_left (by
      rw [abs_of_neg (by linarith [hx.2]),sub_nonpos,le_div_iff₀ hh]; linarith [hx.2]),
      Complex.ofReal_zero,mul_zero]
  have h₄ : ∫ x in h..π, Complex.exp ((-(Complex.I * n)) * x) * hat h x = 0 := by
    refine (integral_congr fun x hx => ?_).trans integral_zero
    rw [Set.uIcc_of_le hπ] at hx
    have hx' : |x| ≤ π := abs_le.mpr ⟨by linarith [hx.1],hx.2⟩
    rw [hat_coe hx',max_eq_left (by
      rw [abs_of_pos (by linarith [hx.1]),sub_nonpos,le_div_iff₀ hh]; linarith [hx.1]),
      Complex.ofReal_zero,mul_zero]
  have h₂ : ∫ x in (-h)..0, Complex.exp ((-(Complex.I * n)) * x) * hat h x =
      ∫ x in (-h)..0, Complex.exp ((-(Complex.I * n)) * x) * (1 + x/h) := by
    refine integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hx' : |x| ≤ π := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
    change Complex.exp _ * hat h x = _
    rw [hat_coe hx',abs_of_nonpos hx.2,max_eq_right (by
      rw [sub_nonneg,div_le_one hh]; linarith [hx.1])]
    push_cast; ring
  have h₃ : ∫ x in (0:ℝ)..h, Complex.exp ((-(Complex.I * n)) * x) * hat h x =
      ∫ x in (0:ℝ)..h, Complex.exp ((-(Complex.I * n)) * x) * (1 - x/h) := by
    refine integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hh.le] at hx
    have hx' : |x| ≤ π := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
    change Complex.exp _ * hat h x = _
    rw [hat_coe hx',abs_of_nonneg hx.1,max_eq_right (by
      rw [sub_nonneg,div_le_one hh]; exact hx.2)]
    push_cast; ring
  rw [h₁,h₂,h₃,h₄,zero_add,add_zero]


lemma hat_area (hh : 0 < h) :
    (∫ x in (-h)..0, Complex.exp ((-(Complex.I * (0:ℤ))) * x) * (1 + x/h)) +
      ∫ x in (0:ℝ)..h, Complex.exp ((-(Complex.I * (0:ℤ))) * x) * (1 - x/h) = h := by
  have hh' : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  simp only [Int.cast_zero,mul_zero,neg_zero,zero_mul,Complex.exp_zero,one_mul]
  have g₁ (x : ℝ) : HasDerivAt (fun y : ℝ => (y:ℂ) + (y:ℂ)^2/(2*(h:ℂ))) ((1:ℂ) + (x:ℂ)/h) x := by
    have h₁ : HasDerivAt (fun y : ℂ => y + y^2/(2*(h:ℂ))) (1 + (2:ℂ)*(x:ℂ)/(2*h)) (x:ℂ) := by
      have := (hasDerivAt_id' (x:ℂ)).add ((hasDerivAt_pow 2 (x:ℂ)).div_const (2*(h:ℂ)))
      convert this using 1
      push_cast; ring
    have := h₁.comp_ofReal
    convert this using 1
    field_simp
  have g₂ (x : ℝ) : HasDerivAt (fun y : ℝ => (y:ℂ) - (y:ℂ)^2/(2*(h:ℂ))) ((1:ℂ) - (x:ℂ)/h) x := by
    have h₁ : HasDerivAt (fun y : ℂ => y - y^2/(2*(h:ℂ))) (1 - (2:ℂ)*(x:ℂ)/(2*h)) (x:ℂ) := by
      have := (hasDerivAt_id' (x:ℂ)).sub ((hasDerivAt_pow 2 (x:ℂ)).div_const (2*(h:ℂ)))
      convert this using 1
      push_cast; ring
    have := h₁.comp_ofReal
    convert this using 1
    field_simp
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => g₁ x)
      ((by fun_prop : Continuous fun x : ℝ => (1:ℂ) + x/h).intervalIntegrable _ _),
    integral_eq_sub_of_hasDerivAt (fun x _ => g₂ x)
      ((by fun_prop : Continuous fun x : ℝ => (1:ℂ) - x/h).intervalIntegrable _ _)]
  push_cast
  field_simp
  ring

theorem hat_coeff (hh : 0 < h) (hπ : h ≤ π) (n : ℤ) :
    fourierCoeff (hat h) n = (hatCoeff h n : ℂ) := by
  rw [fourierCoeff_eq_intervalIntegral (hat h) n (-π),show -π + 2*π = π by ring]
  have he : ∫ x in (-π)..π, fourier (-n) (x : AddCircle (2*π)) • hat h x =
      ∫ x in (-π)..π, Complex.exp ((-(Complex.I * n)) * x) * hat h x := by
    refine integral_congr fun x _ => ?_
    simp only [fourier_coe_apply,smul_eq_mul]
    congr 2
    push_cast
    field_simp
  rw [he,hat_integral hh hπ n]
  have hπ' : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hh' : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  by_cases hn : n = 0
  · subst hn
    rw [hat_area hh,hatCoeff,ite_eq_left rfl,Complex.real_smul]
    push_cast
    field_simp
  · have hn' : (n:ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hc : -(Complex.I * n) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero hn')
    rw [left_piece hc hh,right_piece hc hh,hatCoeff,ite_eq_right hn,Complex.real_smul]
    have hcos : Complex.exp (-(-(Complex.I * n) * h)) + Complex.exp (-(Complex.I * n) * h) =
        2 * Complex.cos (n * h) := by
      rw [Complex.two_cos]
      congr 1 <;> congr 1 <;> ring
    have e₁ : (1:ℂ) / -(Complex.I * n) + (Complex.exp (-(-(Complex.I * n) * h)) - 1) /
        (h * (-(Complex.I * n))^2) + ((Complex.exp (-(Complex.I * n) * h) - 1) /
        (h * (-(Complex.I * n))^2) - 1 / -(Complex.I * n)) =
        (Complex.exp (-(-(Complex.I * n) * h)) + Complex.exp (-(Complex.I * n) * h) - 2) /
          (h * (-(Complex.I * n))^2) := by
      field_simp; ring
    rw [e₁,hcos]
    have hsq : (-(Complex.I * n))^2 = -(n:ℂ)^2 := by
      rw [neg_sq,mul_pow,Complex.I_sq]; ring
    rw [hsq]
    push_cast
    rw [← Complex.ofReal_intCast,← Complex.ofReal_mul,← Complex.ofReal_cos]
    field_simp
    ring

lemma hatCoeff_bound (hh : 0 < h) {n : ℤ} (hn : n ≠ 0) : |hatCoeff h n| ≤ 2 / (π * h) * (1 / (n:ℝ)^2) := by
  rw [hatCoeff,ite_eq_right hn]
  have hn' : (0:ℝ) < (n:ℝ)^2 := by positivity
  have h₁ : 0 ≤ 1 - Real.cos (n*h) := by linarith [Real.cos_le_one (n*h)]
  have h₂ : 1 - Real.cos (n*h) ≤ 2 := by linarith [Real.neg_one_le_cos (n*h)]
  rw [abs_of_nonneg (by positivity)]
  rw [div_le_iff₀ (by positivity)]
  field_simp
  nlinarith [Real.pi_pos]

lemma hatCoeff_nonneg (hh : 0 < h) (n : ℤ) : 0 ≤ hatCoeff h n := by
  unfold hatCoeff
  split
  · positivity
  · have : 0 ≤ 1 - Real.cos (n*h) := by linarith [Real.cos_le_one (n*h)]
    positivity

lemma hatCoeff_summable (hh : 0 < h) : Summable (hatCoeff h) := by
  have hs : Summable (fun n : ℤ => 2 / (π * h) * (1 / (n:ℝ)^2) +
      (if n = 0 then h / (2*π) else 0)) :=
    ((Real.summable_one_div_int_pow.mpr one_lt_two).mul_left _).add
      (hasSum_ite_eq (0:ℤ) (h / (2*π))).summable
  refine Summable.of_norm_bounded hs fun n => ?_
  rw [Real.norm_eq_abs]
  by_cases hn : n = 0
  · subst hn
    rw [hatCoeff,ite_eq_left rfl,ite_eq_left rfl,abs_of_pos (by positivity)]
    simp
  · rw [ite_eq_right hn,add_zero]
    exact hatCoeff_bound hh hn

/-- The hat is the sum of its Fourier series at every point. -/
theorem hat_series (hh : 0 < h) (hπ : h ≤ π) (y : AddCircle (2*π)) :
    HasSum (fun n : ℤ => (hatCoeff h n : ℂ) * fourier n y) (hat h y) := by
  have hs : Summable (fourierCoeff (hat h)) := by
    have := (hatCoeff_summable hh).map (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) Complex.ofRealCLM.continuous
    convert this using 1
    funext n
    rw [hat_coeff hh hπ n]
    rfl
  have h₁ := has_pointwise_sum_fourier_series_of_summable hs y
  simp only [hat_coeff hh hπ,smul_eq_mul] at h₁
  exact h₁


lemma nat_tail (L N : ℕ) :
    ∑ i ∈ Finset.range N, (if L < i then 1/((i:ℝ))^2 else 0) ≤ (2:ℝ)/((L:ℝ)+1) := by
  rw [← Finset.sum_filter]
  have h : (Finset.range N).filter (fun i => L < i) ⊆ Finset.Ioo L N := by
    intro i hi
    simp only [Finset.mem_filter,Finset.mem_range] at hi
    simp only [Finset.mem_Ioo]; omega
  refine (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity).trans ?_
  have := sum_Ioo_inv_sq_le (α:=ℝ) L N
  simpa [one_div] using this

lemma nat_tail' (L N : ℕ) :
    ∑ i ∈ Finset.range N, (if L < i+1 then 1/(((i:ℝ)+1))^2 else 0) ≤ (2:ℝ)/((L:ℝ)+1) := by
  have h₁ : ∑ i ∈ Finset.range N, (if L < i+1 then 1/(((i:ℝ)+1))^2 else 0) =
      ∑ i ∈ Finset.range (N+1), (if L < i then 1/((i:ℝ))^2 else 0) -
        (if L < 0 then 1/((0:ℝ))^2 else 0) := by
    rw [Finset.sum_range_succ']
    push_cast
    ring
  rw [h₁,ite_eq_right (by omega),sub_zero]
  exact nat_tail L (N+1)

/-- The sum of `1/n²` over `|n| > L` is at most `4/(L+1)`. -/
lemma int_tail (L : ℕ) :
    ∑' n : ℤ, (if (L:ℤ) < |n| then 1/((n:ℝ))^2 else 0) ≤ (4:ℝ)/((L:ℝ)+1) := by
  set f : ℤ → ℝ := fun n => if (L:ℤ) < |n| then 1/((n:ℝ))^2 else 0 with hfdef
  have hf (n : ℤ) : 0 ≤ f n := by simp only [f]; split <;> positivity
  have e₁ (n : ℕ) : f n = if L < n then 1/((n:ℝ))^2 else 0 := by
    simp only [f,Nat.abs_cast,Nat.cast_lt,Int.cast_natCast]
  have e₂ (n : ℕ) : f (-((n:ℤ)+1)) = if L < n+1 then 1/(((n:ℝ)+1))^2 else 0 := by
    have : |(-((n:ℤ)+1))| = ((n+1 : ℕ) : ℤ) := by
      rw [abs_neg]; push_cast; exact abs_of_nonneg (by positivity)
    simp only [f,this,Nat.cast_lt]
    push_cast
    rw [neg_sq]
  have b₁ (N : ℕ) : ∑ i ∈ Finset.range N, f i ≤ (2:ℝ)/((L:ℝ)+1) := by
    rw [Finset.sum_congr rfl fun i _ => e₁ i]; exact nat_tail L N
  have b₂ (N : ℕ) : ∑ i ∈ Finset.range N, f (-((i:ℤ)+1)) ≤ (2:ℝ)/((L:ℝ)+1) := by
    rw [Finset.sum_congr rfl fun i _ => e₂ i]; exact nat_tail' L N
  have s₁ : Summable fun n : ℕ => f n := summable_of_sum_range_le (fun n => hf n) b₁
  have s₂ : Summable fun n : ℕ => f (-((n:ℤ)+1)) := summable_of_sum_range_le (fun n => hf _) b₂
  rw [tsum_of_nat_of_neg_add_one s₁ s₂]
  have t₁ := Real.tsum_le_of_sum_range_le (fun n => hf n) b₁
  have t₂ := Real.tsum_le_of_sum_range_le (fun n => hf _) b₂
  have : (4:ℝ)/((L:ℝ)+1) = (2:ℝ)/((L:ℝ)+1) + (2:ℝ)/((L:ℝ)+1) := by ring
  linarith


lemma fourier_norm_apply (n : ℤ) (y : AddCircle (2*π)) : ‖fourier n y‖ = 1 := by
  rw [fourier_apply]; exact Circle.norm_coe _

/-- Truncating the Fourier series of the hat at `|n| ≤ L` costs at most `8/(π h (L+1))`
uniformly. -/
theorem hat_truncate (hh : 0 < h) (hπ : h ≤ π) (L : ℕ) (y : AddCircle (2*π)) :
    ‖hat h y - ∑ n ∈ Finset.Icc (-(L:ℤ)) L, (hatCoeff h n : ℂ) * fourier n y‖ ≤
      2 / (π * h) * ((4:ℝ)/((L:ℝ)+1)) := by
  set S := Finset.Icc (-(L:ℤ)) L
  set f : ℤ → ℂ := fun n => (hatCoeff h n : ℂ) * fourier n y
  have hs := hat_series hh hπ y
  set g : ℤ → ℂ := fun n => if n ∈ S then 0 else f n
  have hfin : HasSum (fun n => if n ∈ S then f n else 0) (∑ n ∈ S, f n) := by
    have := hasSum_sum_of_ne_finset_zero (L:=SummationFilter.unconditional ℤ) (s:=S)
      (f:=fun n => if n ∈ S then f n else 0) (fun n hn => by simp [hn])
    simpa [Finset.sum_ite_mem] using this
  have hg : HasSum g (hat h y - ∑ n ∈ S, f n) := by
    have := hs.sub hfin
    convert this using 1
    funext n
    simp only [g,f]
    split <;> simp
  rw [← hg.tsum_eq]
  have hmem (n : ℤ) : n ∈ S ↔ |n| ≤ L := by
    simp only [S,Finset.mem_Icc,abs_le]
  have hb (n : ℤ) : ‖g n‖ ≤ 2 / (π * h) * (if (L:ℤ) < |n| then 1/((n:ℝ))^2 else 0) := by
    simp only [g]
    by_cases hn : n ∈ S
    · rw [if_pos hn,norm_zero,if_neg (by rw [hmem] at hn; omega),mul_zero]
    · rw [if_neg hn,if_pos (by rw [hmem] at hn; omega)]
      simp only [f,norm_mul,fourier_norm_apply,mul_one,Complex.norm_real,Real.norm_eq_abs]
      have hn0 : n ≠ 0 := by rintro rfl; exact hn (by simp [S])
      exact hatCoeff_bound hh hn0
  have hsum : Summable fun n : ℤ => 2 / (π * h) * (if (L:ℤ) < |n| then 1/((n:ℝ))^2 else 0) := by
    refine ((Real.summable_one_div_int_pow.mpr one_lt_two).mul_left (2/(π*h))).of_nonneg_of_le
      (fun n => by split <;> positivity) fun n => ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    split <;> simp; positivity
  have hgs : Summable fun n => ‖g n‖ := hsum.of_nonneg_of_le (fun n => norm_nonneg _) hb
  refine (norm_tsum_le_tsum_norm hgs).trans ((hgs.tsum_le_tsum hb hsum).trans ?_)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (int_tail L) (by positivity)

end Hat

end Kpz.ThermalPressure
