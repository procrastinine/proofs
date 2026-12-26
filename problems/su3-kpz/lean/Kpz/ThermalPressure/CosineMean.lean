import Mathlib

/-!
# Fourier coefficients from their second differences

The cosine coefficients of an integrable weight tend to zero on average,
because the mean of `cos (xθ)` over the integers `x` vanishes at every
angle that is not a multiple of `2π`. A sequence of such coefficients is
therefore determined by its second difference. For the sine coefficients
this is simpler: an odd sequence with vanishing second difference is linear,
and the sine coefficients of an integrable weight are bounded.
-/

noncomputable section

open Real MeasureTheory Filter Finset
open scoped Topology BigOperators

namespace Kpz.ThermalPressure.Pulse

/-- The mean of the first `n` cosines at an angle. -/
def cosineMean (n : ℕ) (θ : ℝ) : ℝ := (∑ x ∈ range n, cos (x*θ))/n

lemma cosineMean_bound (n : ℕ) (θ : ℝ) : |cosineMean n θ| ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [cosineMean]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [cosineMean,abs_div,abs_of_pos hn',div_le_one hn']
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => abs_cos_le_one _).trans ?_)
  simp

lemma cosine_sum (n : ℕ) (θ : ℝ) :
    (∑ x ∈ range n, cos (x*θ))*(2*sin (θ/2)) = sin ((n-1/2)*θ) + sin (θ/2) := by
  induction n with
  | zero =>
    rw [sum_range_zero,zero_mul,Nat.cast_zero,show (0-1/2)*θ = -(θ/2) by ring,sin_neg]
    ring
  | succ n ih =>
    rw [sum_range_succ,add_mul,ih]
    push_cast
    have h₁ := sin_sub_sin ((n+1-1/2)*θ) ((n-1/2)*θ)
    rw [show ((n+1-1/2)*θ-(n-1/2)*θ)/2 = θ/2 by ring,
      show ((n+1-1/2)*θ+(n-1/2)*θ)/2 = n*θ by ring] at h₁
    linarith

lemma cosineMean_measurable (n : ℕ) : Measurable (cosineMean n) := by
  unfold cosineMean
  fun_prop

lemma cosineMean_tendsto {θ : ℝ} (h : sin (θ/2) ≠ 0) :
    Tendsto (fun n => cosineMean n θ) atTop (𝓝 0) := by
  have hs : 0 < |2*sin (θ/2)| := abs_pos.mpr (mul_ne_zero two_ne_zero h)
  have h₁ : Tendsto (fun n : ℕ => 2/|2*sin (θ/2)|/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  refine squeeze_zero_norm (fun n => ?_) h₁
  rw [cosineMean,norm_div,Real.norm_eq_abs,Real.norm_eq_abs,Nat.abs_cast]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  rw [le_div_iff₀ hs,← abs_mul,cosine_sum]
  refine (abs_add_le _ _).trans ?_
  linarith [abs_sin_le_one ((n-1/2)*θ),abs_sin_le_one (θ/2)]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The mean of the cosine coefficients of an integrable weight tends to zero if the weight
vanishes at the multiples of `2π`. -/
lemma mean_coefficients {μ : Measure Ω} {θ f : Ω → ℝ} (hθ : Measurable θ) (hf : Integrable f μ)
    (h₀ : ∀ᵐ w ∂μ, sin (θ w/2) = 0 → f w = 0) :
    Tendsto (fun n : ℕ => (∑ x ∈ range n, ∫ w, cos (x*θ w)*f w ∂μ)/n) atTop (𝓝 0) := by
  have hi (x : ℕ) : Integrable (fun w => cos (x*θ w)*f w) μ :=
    hf.bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun w => abs_cos_le_one _)
  have h₁ (n : ℕ) : (∑ x ∈ range n, ∫ w, cos (x*θ w)*f w ∂μ)/n =
      ∫ w, cosineMean n (θ w)*f w ∂μ := by
    rw [← integral_finsetSum _ fun x _ => hi x,← integral_div]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [cosineMean]
    rw [← sum_mul]; ring
  simp only [h₁]
  have h₂ := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun (n : ℕ) w => cosineMean n (θ w)*f w) (f := fun _ => 0) (fun w => |f w|)
    (fun n => by
      exact ((cosineMean_measurable n).comp hθ).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    hf.abs
    (fun n => ae_of_all _ fun w => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (cosineMean_bound _ _))
    (h₀.mono fun w hw => by
      by_cases h : sin (θ w/2) = 0
      · simp only [hw h,mul_zero]; exact tendsto_const_nhds
      · simpa using (cosineMean_tendsto h).mul_const (f w))
  simpa using h₂

/-- An even sequence with vanishing second difference and vanishing mean is zero. -/
lemma zero_of_mean {B : ℤ → ℝ} (he : ∀ x, B (-x) = B x)
    (h : ∀ x, B (x+1) + B (x-1) - 2*B x = 0)
    (hm : Tendsto (fun n : ℕ => (∑ x ∈ range n, B x)/n) atTop (𝓝 0)) (x : ℤ) : B x = 0 := by
  have h₁ : B 1 = B 0 := by
    have h₂ := h 0
    rw [zero_add,zero_sub,he] at h₂
    linarith
  have h₂ (n : ℕ) : B n = B 0 ∧ B (n+1) = B 0 := by
    induction n with
    | zero => exact ⟨rfl,by simpa using h₁⟩
    | succ n ih =>
      have h₃ := h (n+1)
      rw [add_sub_cancel_right,ih.1,ih.2] at h₃
      refine ⟨by exact_mod_cast ih.2,?_⟩
      push_cast
      linarith
  have h₃ : B 0 = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hm
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [sum_congr rfl fun x _ => (h₂ x).1,sum_const,card_range,nsmul_eq_mul,
      mul_div_cancel_left₀ _ hn']
  rcases Int.eq_nat_or_neg x with ⟨n,rfl | rfl⟩
  · rw [(h₂ n).1,h₃]
  · rw [he,(h₂ n).1,h₃]

/-- The second difference of the cosine coefficients. -/
lemma second_coefficients {μ : Measure Ω} {θ f : Ω → ℝ} (hf : Integrable f μ) (hθ : Measurable θ)
    (x : ℤ) : (∫ w, cos ((x+1:ℤ)*θ w)*f w ∂μ) + (∫ w, cos ((x-1:ℤ)*θ w)*f w ∂μ) -
      2*∫ w, cos (x*θ w)*f w ∂μ = -∫ w, cos (x*θ w)*((2-2*cos (θ w))*f w) ∂μ := by
  have hi (x : ℤ) : Integrable (fun w => cos (x*θ w)*f w) μ :=
    hf.bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun w => abs_cos_le_one _)
  rw [← integral_const_mul,← integral_add (hi _) (hi _),← integral_neg,
    ← integral_sub (f := fun w => cos ((x+1:ℤ)*θ w)*f w + cos ((x-1:ℤ)*θ w)*f w)
      ((hi _).add (hi _)) ((hi x).const_mul 2)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only
  push_cast
  rw [show ((x:ℝ)+1)*θ w = x*θ w+θ w by ring,show ((x:ℝ)-1)*θ w = x*θ w-θ w by ring,
    cos_add,cos_sub]
  ring

/-- **Cosine coefficients are determined by their second difference.** Two integrable weights,
each of which vanishes at the multiples of `2π`, have the same cosine coefficients if the second
differences of these coefficients agree. -/
theorem cosine_unique {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    {θ f : Ω → ℝ} {φ g : Ω' → ℝ} (hθ : Measurable θ) (hφ : Measurable φ)
    (hf : Integrable f μ) (hg : Integrable g ν)
    (hf₀ : ∀ᵐ w ∂μ, sin (θ w/2) = 0 → f w = 0) (hg₀ : ∀ᵐ w ∂ν, sin (φ w/2) = 0 → g w = 0)
    (h : ∀ x : ℤ, ∫ w, cos (x*θ w)*((2-2*cos (θ w))*f w) ∂μ =
      ∫ w, cos (x*φ w)*((2-2*cos (φ w))*g w) ∂ν) (x : ℤ) :
    ∫ w, cos (x*θ w)*f w ∂μ = ∫ w, cos (x*φ w)*g w ∂ν := by
  have h₁ := zero_of_mean (B := fun x => (∫ w, cos (x*θ w)*f w ∂μ) - ∫ w, cos (x*φ w)*g w ∂ν)
    (fun x => by simp only [Int.cast_neg,neg_mul,cos_neg])
    (fun x => by linarith [second_coefficients hf hθ x,second_coefficients hg hφ x,h x])
    (by
      have h₂ := (mean_coefficients hθ hf hf₀).sub (mean_coefficients hφ hg hg₀)
      rw [sub_zero] at h₂
      refine h₂.congr fun n => ?_
      rw [← sub_div,← sum_sub_distrib]
      simp only [Int.cast_natCast]) x
  exact sub_eq_zero.mp h₁

/-- An odd bounded sequence with vanishing second difference is zero. -/
lemma zero_of_bounded {B : ℤ → ℝ} (ho : ∀ x, B (-x) = -B x)
    (h : ∀ x, B (x+1) + B (x-1) - 2*B x = 0) {M : ℝ} (hM : ∀ x, |B x| ≤ M) (x : ℤ) : B x = 0 := by
  have h₀ : B 0 = 0 := by
    have := ho 0
    rw [neg_zero] at this
    linarith
  have h₁ (n : ℕ) : B n = n*B 1 ∧ B (n+1) = (n+1)*B 1 := by
    induction n with
    | zero => simp [h₀]
    | succ n ih =>
      have h₂ := h (n+1)
      rw [add_sub_cancel_right,ih.1,ih.2] at h₂
      refine ⟨by exact_mod_cast ih.2,?_⟩
      push_cast
      linarith
  have h₂ : B 1 = 0 := by
    by_contra hne
    obtain ⟨n,hn⟩ := exists_nat_gt (M/|B 1|)
    have h₃ := hM n
    rw [(h₁ n).1,abs_mul,Nat.abs_cast] at h₃
    rw [div_lt_iff₀ (abs_pos.mpr hne)] at hn
    linarith
  rcases Int.eq_nat_or_neg x with ⟨n,rfl | rfl⟩
  · rw [(h₁ n).1,h₂,mul_zero]
  · rw [ho,(h₁ n).1,h₂,mul_zero,neg_zero]

lemma sine_bounded {μ : Measure Ω} {θ f : Ω → ℝ} (hf : Integrable f μ) (x : ℝ) :
    |∫ w, sin (x*θ w)*f w ∂μ| ≤ ∫ w, |f w| ∂μ := by
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hf.abs (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)

/-- The second difference of the sine coefficients. -/
lemma second_sine {μ : Measure Ω} {θ f : Ω → ℝ} (hf : Integrable f μ) (hθ : Measurable θ)
    (x : ℤ) : (∫ w, sin ((x+1:ℤ)*θ w)*f w ∂μ) + (∫ w, sin ((x-1:ℤ)*θ w)*f w ∂μ) -
      2*∫ w, sin (x*θ w)*f w ∂μ = -∫ w, sin (x*θ w)*((2-2*cos (θ w))*f w) ∂μ := by
  have hi (x : ℤ) : Integrable (fun w => sin (x*θ w)*f w) μ :=
    hf.bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun w => abs_sin_le_one _)
  rw [← integral_const_mul,← integral_add (hi _) (hi _),← integral_neg,
    ← integral_sub (f := fun w => sin ((x+1:ℤ)*θ w)*f w + sin ((x-1:ℤ)*θ w)*f w)
      ((hi _).add (hi _)) ((hi x).const_mul 2)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only
  push_cast
  rw [show ((x:ℝ)+1)*θ w = x*θ w+θ w by ring,show ((x:ℝ)-1)*θ w = x*θ w-θ w by ring,
    sin_add,sin_sub]
  ring

/-- **Sine coefficients are determined by their second difference.** -/
theorem sine_unique {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    {θ f : Ω → ℝ} {φ g : Ω' → ℝ} (hθ : Measurable θ) (hφ : Measurable φ)
    (hf : Integrable f μ) (hg : Integrable g ν)
    (h : ∀ x : ℤ, ∫ w, sin (x*θ w)*((2-2*cos (θ w))*f w) ∂μ =
      ∫ w, sin (x*φ w)*((2-2*cos (φ w))*g w) ∂ν) (x : ℤ) :
    ∫ w, sin (x*θ w)*f w ∂μ = ∫ w, sin (x*φ w)*g w ∂ν := by
  have h₁ := zero_of_bounded (B := fun x => (∫ w, sin (x*θ w)*f w ∂μ) - ∫ w, sin (x*φ w)*g w ∂ν)
    (M := (∫ w, |f w| ∂μ) + ∫ w, |g w| ∂ν)
    (fun x => by
      simp only [Int.cast_neg,neg_mul,sin_neg,integral_neg]
      ring)
    (fun x => by linarith [second_sine hf hθ x,second_sine hg hφ x,h x])
    (fun x => (abs_sub _ _).trans (add_le_add (sine_bounded hf _) (sine_bounded hg _))) x
  exact sub_eq_zero.mp h₁

end Kpz.ThermalPressure.Pulse
