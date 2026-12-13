module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A second-moment bound from unit charge steps

Let an upward step take a state of charge $m$ to a state of charge $m+1$.
If the change in the dimensionless energy is $b(2m+1)$, the Gibbs weights
relate $(m+1/2)e^{-bm}$ at the start to $(m+1/2)e^{b(m+1)}$ at the end.
Missing steps can only strengthen the resulting inequality when they are
missing on the appropriate side of zero. This gives a variance estimate
uniform in the lengths and multiplicities of the spin multiplets.
-/

noncomputable section
namespace Squeezing.Axial

def lowerTest (b m : ℝ) : ℝ := (m - 1/2) * Real.exp (b*m)

def upperTest (b m : ℝ) : ℝ := (m + 1/2) * Real.exp (-(b*m))

/-- Only the exclusion of nonzero charges of magnitude less than $1/2$
is needed for this pointwise estimate. -/
theorem test_gap (b m : ℝ) (hb : 0 < b)
    (hm : m = 0 ∨ 1/2 ≤ |m|) :
    m^2 ≤ (1/(2*b) + 1/4) * (1 + lowerTest b m - upperTest b m) := by
  have pos (x : ℝ) (hx : 1/2 ≤ x) :
      x^2 ≤ (1/(2*b) + 1/4) * (1 + lowerTest b x - upperTest b x) := by
    have hx₀ : 0 ≤ x := by linarith
    have hz : 0 ≤ b*x := by positivity
    have h₁ : 2*(b*x) ≤ Real.exp (b*x) - Real.exp (-(b*x)) := by
      have h := Real.self_le_sinh_iff.mpr hz
      rw [Real.sinh_eq] at h
      linarith
    have h₂ : Real.exp (-(b*x)) ≤ 1/(1+b*x) := by
      rw [Real.exp_neg, ←one_div]
      apply one_div_le_one_div_of_le (by positivity)
      linarith [Real.add_one_le_exp (b*x)]
    have h₃ : (b*x)^2/(1+b*x) ≤ (b*x)^2/(1+b/2) := by
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      nlinarith
    have h₄ : 1/(1+b*x) - (b*x)^2/(1+b*x) = 1 - b*x := by
      field_simp
      ring
    have h₅ : 2*b*x^2 - (b*x)^2/(1+b/2) ≤ 1 + lowerTest b x - upperTest b x := by
      unfold lowerTest upperTest
      linear_combination (x-1/2)*h₁ + h₂ + h₃ + h₄
    have he : x^2 = (1/(2*b) + 1/4)*(2*b*x^2 - (b*x)^2/(1+b/2)) := by
      field_simp
      ring
    exact he.le.trans (mul_le_mul_of_nonneg_left h₅ (by positivity))
  rcases hm with rfl|hm
  · norm_num [lowerTest, upperTest]
  rcases le_or_gt 0 m with h|h
  · rw [abs_of_nonneg h] at hm
    exact pos m hm
  · rw [abs_of_neg h] at hm
    have hp := pos (-m) hm
    rw [neg_sq] at hp
    apply hp.trans
    apply le_of_eq
    simp only [lowerTest, upperTest, mul_neg, neg_neg]
    ring


variable {ι : Type*} [Fintype ι]

/-- An upward transition. Every column has unit mass unless it is the
start of a multiplet. A row may vanish at the opposite end. -/
structure Steps (m : ι → ℝ) where
  p : ι → ι → ℝ
  nonneg : ∀ i j, 0 ≤ p i j
  step : ∀ i j, p i j ≠ 0 → m j = m i + 1
  row : ∀ i, (∑ j, p i j) = 1 ∨ ((∑ j, p i j) = 0 ∧ 0 ≤ m i)
  col : ∀ j, (∑ i, p i j) = 1 ∨ ((∑ i, p i j) = 0 ∧ m j ≤ 0)

theorem Steps.transfer {m : ι → ℝ} (s : Steps m) (f g : ι → ℝ)
    (hf : ∀ j, m j ≤ 0 → f j ≤ 0) (hg : ∀ i, 0 ≤ m i → 0 ≤ g i)
    (h : ∀ i j, s.p i j ≠ 0 → f j ≤ g i) :
    ∑ j, f j ≤ ∑ i, g i := by
  calc
    _ ≤ ∑ j, ∑ i, s.p i j * f j := by
      apply Finset.sum_le_sum
      intro j _
      rw [←Finset.sum_mul]
      rcases s.col j with he | ⟨he,hm⟩
      · rw [he,one_mul]
      · rw [he,zero_mul]
        exact hf j hm
    _ ≤ ∑ i, ∑ j, s.p i j * g i := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases hp : s.p i j = 0
      · simp [hp]
      · exact mul_le_mul_of_nonneg_left (h i j hp) (s.nonneg i j)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [←Finset.sum_mul]
      rcases s.row i with he | ⟨he,hm⟩
      · rw [he,one_mul]
      · rw [he,zero_mul]
        exact hg i hm

/-- A weighted one-step inequality suffices. The analogue for a more confining
axial potential follows from the same proof whenever its weights satisfy
the indicated inequality on each upward edge. -/
theorem Steps.moment_bound [Nonempty ι] {m : ι → ℝ} (s : Steps m)
    (b : ℝ) (hb : 0 < b) (hm : ∀ i, m i = 0 ∨ 1/2 ≤ |m i|)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (h : ∀ i j, s.p i j ≠ 0 → w j * lowerTest b (m j) ≤ w i * upperTest b (m i)) :
    (∑ i, w i * m i ^ 2)/(∑ i, w i) ≤ 1/(2*b) + 1/4 := by
  have hw₀ : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  apply (div_le_iff₀ hw₀).mpr
  have ht := s.transfer (fun j => w j * lowerTest b (m j))
    (fun i => w i * upperTest b (m i)) (fun j hmj => by
      unfold lowerTest
      exact mul_nonpos_of_nonneg_of_nonpos (hw j).le
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le))
    (fun i hmi => by
      unfold upperTest
      exact mul_nonneg (hw i).le (mul_nonneg (by linarith) (Real.exp_pos _).le)) h
  calc
    _ ≤ (1/(2*b)+1/4) * ∑ i, (w i + w i * lowerTest b (m i) - w i * upperTest b (m i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have hi := hw i
      linear_combination (w i)*test_gap b (m i) hb (hm i)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      linarith

/-- In a quadratic potential the transfer of the test function on an
individual edge is exact. -/
theorem quadratic_transfer {b m n u v : ℝ} (hn : n = m+1)
    (hv : v = u - b*(2*m+1)) :
    Real.exp v * lowerTest b n = Real.exp u * upperTest b m := by
  rw [hn,hv,lowerTest,upperTest,← mul_assoc, mul_right_comm, ← Real.exp_add,
    ←mul_assoc (Real.exp u), mul_right_comm (Real.exp u), ← Real.exp_add]
  rw [show u - b * (2*m+1) + b*(m+1) = u + -(b*m) by ring]
  ring

end Squeezing.Axial
