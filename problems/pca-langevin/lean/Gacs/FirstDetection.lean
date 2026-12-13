import Gacs.CA

/-!
# Amplitude integration up to the first erroneous read

The vector amplitude is supported on times before every first detection.
For each record the test counts may be different. Normalizing a product of
one-sided exponential densities permits the counts themselves to be used
as integration weights.
-/

noncomputable section
open MeasureTheory Set Real Finset

namespace Gacs.Detection

def delay (b u : ℝ) (s : ℝ) := (b * exp (-(b*u))) *
  (Iic u).indicator (fun x => exp (b*x)) s

theorem delay_pos {b : ℝ} (hb : 0 < b) (u s : ℝ) : 0 ≤ delay b u s := by
  unfold delay
  exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun x _ => (exp_pos _).le) _)

theorem delay_value {s u : ℝ} (b : ℝ) (h : s ≤ u) :
    delay b u s = b * exp (-(b * (u-s))) := by
  rw [delay, Set.indicator_of_mem (Set.mem_Iic.mpr h), mul_assoc, ← exp_add]
  congr 2
  ring

theorem delay_int {b : ℝ} (hb : 0 < b) (u : ℝ) : Integrable (delay b u) :=
  ((integrableOn_exp_mul_Iic hb u).integrable_indicator measurableSet_Iic).const_mul _

theorem delay_one {b : ℝ} (hb : 0 < b) (u : ℝ) :
    (∫ s, delay b u s) = 1 := by
  unfold delay
  rw [integral_const_mul, integral_indicator measurableSet_Iic,
    integral_exp_mul_Iic hb, exp_neg]
  have h := exp_pos (b*u)
  field_simp

variable {I : Type*} [Fintype I]

def weight (b u s : I → ℝ) := ∏ i, delay (b i) (u i) (s i)

def elapsed (b u s : I → ℝ) := ∑ i, b i * (u i - s i)

theorem normed {b : I → ℝ} (hb : ∀ i, 0 < b i) (u : I → ℝ) :
    Integrable (weight b u) ∧ (∫ s, weight b u s) = 1 := by
  constructor
  · exact Integrable.fintype_prod (f := fun i => delay (b i) (u i))
      (μ := fun _ => volume) fun i => delay_int (hb i) _
  · unfold weight
    rw [integral_fintype_prod_volume_eq_prod (fun i => delay (b i) (u i))]
    exact prod_eq_one fun i _ => delay_one (hb i) _

theorem value (b : I → ℝ) {u s : I → ℝ} (hs : s ≤ u) :
    weight b u s = (∏ i, b i) * exp (-(elapsed b u s)) := by
  unfold weight elapsed
  rw [← sum_neg_distrib, exp_sum, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => delay_value _ (hs i)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem young (z q x t : ℝ) :
    2 * (q * z) * x ≤ q * z^2 * (q * exp (-t)) + exp t * x^2 := by
  rw [exp_neg]
  have h := mul_nonneg (inv_pos.mpr (exp_pos t)).le (sq_nonneg (q*z-exp t*x))
  have e := exp_pos t
  field_simp at h ⊢
  nlinarith

/-- A continuous weighted Cauchy inequality for an arbitrary number of
insertions. Extend the amplitude by zero outside its time windows. -/
theorem recorded {b : I → ℝ} (hb : ∀ i, 0 < b i) (u : I → ℝ)
    (v : (I → ℝ) → E) (hv : Integrable v)
    (hr : ∀ s, ¬s ≤ u → v s = 0)
    (hi : Integrable fun s => exp (elapsed b u s) * ‖v s‖ ^ 2) :
    (∏ i, b i) * ‖∫ s, v s‖ ^ 2 ≤ ∫ s, exp (elapsed b u s) * ‖v s‖ ^ 2 := by
  let q := ∏ i, b i
  let z := ‖∫ s, v s‖
  have hq : 0 < q := prod_pos fun i _ => hb i
  have hz : 0 ≤ z := norm_nonneg _
  obtain ⟨hw, hw'⟩ := normed hb u
  have hy (s : I → ℝ) : 2 * (q * z) * ‖v s‖ ≤
      q * z^2 * weight b u s + exp (elapsed b u s) * ‖v s‖ ^ 2 := by
    by_cases h : s ≤ u
    · rw [value b h]
      exact young z q _ _
    · rw [hr s h, norm_zero, mul_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
      exact mul_nonneg (by positivity) (prod_nonneg fun i _ => delay_pos (hb i) _ _)
  have he := integral_mono (hv.norm.const_mul (2 * (q * z)))
    ((hw.const_mul (q * z^2)).add hi) hy
  simp only [Pi.add_apply] at he
  rw [integral_add (hw.const_mul _) hi, integral_const_mul, integral_const_mul, hw'] at he
  have he' := (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm v)
    (by positivity : 0 ≤ 2 * (q * z))).trans he
  change 2 * (q * z) * z ≤ _ at he'
  change q * z^2 ≤ _
  linarith

end Gacs.Detection
