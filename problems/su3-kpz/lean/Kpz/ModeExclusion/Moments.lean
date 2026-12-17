import Kpz.Defs

/-!
# Moments of block differences

All moment identities are for genuine random variables on a probability
space. The two summands need not be independent when the moments of a
single difference are expanded.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ}

/-- Uncentered moment used below for variables with zero mean. -/
def raw (μ : Measure Ω) (X : Ω → ℝ) (n : ℕ) : ℝ := ∫ ω, X ω ^ n ∂μ

def joint (μ : Measure Ω) (X Y : Ω → ℝ) (a b : ℕ) : ℝ :=
  ∫ ω, X ω ^ a * Y ω ^ b ∂μ

/-- Fourth cumulant on the subspace of centered variables. -/
def cumulant (μ : Measure Ω) (X : Ω → ℝ) : ℝ := raw μ X 4 - 3 * raw μ X 2 ^ 2

omit [IsProbabilityMeasure μ] in
lemma raw_nonnegative {n : ℕ} (h : Even n) : 0 ≤ raw μ X n :=
  integral_nonneg (fun _ => h.pow_nonneg _)

omit [IsProbabilityMeasure μ] in
lemma raw_scale (μ : Measure Ω) (X : Ω → ℝ) (a : ℝ) (n : ℕ) :
    raw μ (a • X) n = a ^ n * raw μ X n := by
  simp only [raw,Pi.smul_apply,smul_eq_mul,mul_pow,integral_const_mul]

omit [IsProbabilityMeasure μ] in
lemma cumulant_scale (μ : Measure Ω) (X : Ω → ℝ) (a : ℝ) :
    cumulant μ (a • X) = a ^ 4 * cumulant μ X := by
  rw [cumulant,cumulant,raw_scale,raw_scale]
  ring

omit [IsProbabilityMeasure μ] in
lemma pow_integrable {n : ℕ} (hx : MemLp X (n : ℝ≥0∞) μ) (hn : n ≠ 0) :
    Integrable (fun ω => X ω ^ n) μ := by
  refine Integrable.mono' (hx.integrable_norm_pow hn)
    ((hx.aemeasurable.pow_const n).aestronglyMeasurable) ?_
  exact Eventually.of_forall fun _ => (norm_pow _ _).le

lemma mixed_integrable {a b n : ℕ} (hx : MemLp X (n : ℝ≥0∞) μ)
    (hy : MemLp Y (n : ℝ≥0∞) μ) (hn : n ≠ 0) (h : a+b ≤ n) :
    Integrable (fun ω => X ω ^ a * Y ω ^ b) μ := by
  refine Integrable.mono' (((integrable_const (μ:=μ) (1:ℝ)).fun_add
    (hx.integrable_norm_pow hn)).fun_add (hy.integrable_norm_pow hn))
    (((hx.aemeasurable.pow_const a).mul (hy.aemeasurable.pow_const b)).aestronglyMeasurable) ?_
  filter_upwards with ω
  rw [norm_mul,norm_pow,norm_pow]
  let m := max 1 (max ‖X ω‖ ‖Y ω‖)
  have hm : 1 ≤ m := le_max_left _ _
  have hX : ‖X ω‖ ≤ m := le_max_of_le_right (le_max_left _ _)
  have hY : ‖Y ω‖ ≤ m := le_max_of_le_right (le_max_right _ _)
  calc
    _ ≤ m^a*m^b := by gcongr
    _ ≤ m^n := by rw [← pow_add]; exact pow_le_pow_right₀ hm h
    _ ≤ _ := by
      unfold m
      rcases max_choice 1 (max ‖X ω‖ ‖Y ω‖) with h₁|h₁ <;> rw [h₁]
      · rw [one_pow]; linarith [show 0 ≤ ‖X ω‖^n by positivity,show 0 ≤ ‖Y ω‖^n by positivity]
      rcases max_choice ‖X ω‖ ‖Y ω‖ with h₂|h₂ <;> rw [h₂] <;>
        linarith [show 0 ≤ ‖X ω‖^n by positivity,show 0 ≤ ‖Y ω‖^n by positivity]

lemma mixed4 {a b : ℕ} (hx : MemLp X 4 μ) (hy : MemLp Y 4 μ) (h : a+b ≤ 4) :
    Integrable (fun ω => X ω ^ a * Y ω ^ b) μ :=
  mixed_integrable (n:=4) (by simpa using hx) (by simpa using hy) (by decide) h

lemma raw2_integrable (hx : MemLp X 4 μ) : Integrable (fun ω => X ω ^ 2) μ :=
  (hx.mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 4)).integrable_sq

omit [IsProbabilityMeasure μ] in
lemma raw4_integrable (hx : MemLp X 4 μ) : Integrable (fun ω => X ω ^ 4) μ :=
  pow_integrable (by simpa using hx) (by decide)

lemma raw2_add (hx : MemLp X 4 μ) (hy : MemLp Y 4 μ) :
    raw μ (X + Y) 2 = raw μ X 2 + raw μ Y 2 + 2 * joint μ X Y 1 1 := by
  have E (ω : Ω) : (X+Y) ω ^ 2 = X ω^2 + Y ω^2 + 2 * (X ω^1 * Y ω^1) := by
    rw [Pi.add_apply]
    ring
  simp only [raw,joint,E]
  rw [integral_add ((raw2_integrable hx).fun_add (raw2_integrable hy))
    ((mixed4 hx hy (by decide : 1+1 ≤ 4)).const_mul 2),
    integral_add (raw2_integrable hx) (raw2_integrable hy),integral_const_mul]

lemma raw4_add (hx : MemLp X 4 μ) (hy : MemLp Y 4 μ) :
    raw μ (X + Y) 4 = raw μ X 4 + raw μ Y 4 + 4 * joint μ X Y 3 1 +
      4 * joint μ X Y 1 3 + 6 * joint μ X Y 2 2 := by
  have E (ω : Ω) : (X+Y) ω ^ 4 = X ω^4 + Y ω^4 + 4 * (X ω^3 * Y ω^1) +
      4 * (X ω^1 * Y ω^3) + 6 * (X ω^2 * Y ω^2) := by
    rw [Pi.add_apply]
    ring
  have h₁ := (raw4_integrable hx).fun_add (raw4_integrable hy)
  have h₂ := (mixed4 hx hy (by decide : 3+1 ≤ 4)).const_mul 4
  have h₃ := (mixed4 hx hy (by decide : 1+3 ≤ 4)).const_mul 4
  have h₄ := (mixed4 hx hy (by decide : 2+2 ≤ 4)).const_mul 6
  simp only [raw,joint,E]
  rw [integral_add ((h₁.fun_add h₂).fun_add h₃) h₄,integral_add (h₁.fun_add h₂) h₃,
    integral_add h₁ h₂,integral_add (raw4_integrable hx) (raw4_integrable hy),
    integral_const_mul,integral_const_mul,integral_const_mul]

lemma cumulant_difference {r : ℝ} (hx : MemLp X 4 μ) (hy : MemLp Y 4 μ)
    (hx₂ : raw μ X 2 = r) (hy₂ : raw μ Y 2 = r)
    (hx₄ : raw μ X 4 = 3*r^2) (hy₄ : raw μ Y 4 = 3*r^2) :
    cumulant μ (X-Y) =
      6 * (joint μ X Y 2 2 - r^2) - 4 * (joint μ X Y 3 1 - 3*r*joint μ X Y 1 1) -
      4 * (joint μ X Y 1 3 - 3*r*joint μ X Y 1 1) - 12 * joint μ X Y 1 1 ^ 2 := by
  rw [sub_eq_add_neg,cumulant,raw4_add hx hy.neg,raw2_add hx hy.neg]
  have he (n : ℕ) : raw μ (-Y) n = (-1:ℝ)^n * raw μ Y n := by
    simpa using raw_scale μ Y (-1) n
  have he' (n m : ℕ) : joint μ X (-Y) n m = (-1:ℝ)^m * joint μ X Y n m := by
    simp only [joint,Pi.neg_apply,neg_eq_neg_one_mul (Y _),mul_pow,mul_left_comm (X _ ^ n),
      integral_const_mul]
  rw [he,he,he',he',he',he',hx₂,hy₂,hx₄,hy₄]
  ring

end Kpz.ModeExclusion
