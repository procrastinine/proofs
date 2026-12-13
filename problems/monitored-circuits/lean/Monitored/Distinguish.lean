module

public import Monitored.Hollow

/-!
# Distinguishing a conditional ensemble from the mean

For the coefficient matrix of a pure state, a measurement outcome
corresponds to one column. The distinguishability of that column
by a binary test is bounded using only the two-by-two minors that
involve it. All expressions are homogeneous in the squared norm.
-/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped ComplexConjugate Matrix

namespace Monitored.Local

variable {B I : Type*} [Fintype B] [Fintype I]

def selected (M : Matrix B I ℂ) (S : Finset B) (j : I) : ℝ := ∑ b ∈ S, Complex.normSq (M b j)

def gap (M : Matrix B I ℂ) (j k : I) :=
  colMass M j * colMass M k - Complex.normSq ((Mᴴ * M) j k)

omit [Fintype I] [Fintype B] in
theorem selected_nonneg (M : Matrix B I ℂ) (S : Finset B) (j : I) :
    0 ≤ selected M S j := sum_nonneg fun _ _ => Complex.normSq_nonneg _

omit [Fintype I] [Fintype B] in
theorem inner_selected (M : Matrix B I ℂ) (S : Finset B) (j k : I) :
    ‖∑ b ∈ S, conj (M b j) * M b k‖ ≤ √(selected M S j) * √(selected M S k) := by
  refine (norm_sum_le _ _).trans ?_
  have h := Real.sum_sqrt_mul_sqrt_le S (fun b => Complex.normSq_nonneg (M b j))
    (fun b => Complex.normSq_nonneg (M b k))
  simpa only [selected, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _),
    norm_mul, Complex.norm_conj] using h

theorem scalar_gap {x y u v w : ℝ} (hw : 0 ≤ w) (h : w ≤ x * u + y * v) :
    (x^2 * (u^2 + v^2) - (x^2 + y^2) * u^2)^2 ≤
      ((x^2 + y^2) * (u^2 + v^2) - w^2) * ((x^2 + y^2) * (u^2 + v^2)) := by
  have h₁ : (x*v-y*u)^2 ≤ (x^2+y^2)*(u^2+v^2) - w^2 :=
    by nlinarith only [sq_le_sq' ((neg_nonpos.mpr (hw.trans h)).trans hw) h]
  have h₂ : (x*v+y*u)^2 ≤ (x^2+y^2)*(u^2+v^2) :=
    by nlinarith only [sq_nonneg (x*u-y*v)]
  rw [show x^2 * (u^2 + v^2) - (x^2 + y^2) * u^2 = (x*v-y*u)*(x*v+y*u) by ring, mul_pow]
  exact mul_le_mul h₁ h₂ (sq_nonneg _) ((sq_nonneg _).trans h₁)

omit [Fintype I] in
theorem pair_bound (M : Matrix B I ℂ) (S : Finset B) (j k : I) :
    (selected M S j * colMass M k - colMass M j * selected M S k)^2 ≤
      gap M j k * (colMass M j * colMass M k) := by
  classical
  have hs (l : I) : selected M S l + selected M Sᶜ l = colMass M l :=
    sum_add_sum_compl S _
  have h : ‖(Mᴴ * M) j k‖ ≤
      √(selected M S j) * √(selected M S k) + √(selected M Sᶜ j) * √(selected M Sᶜ k) := by
    simp only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def]
    rw [← sum_add_sum_compl S]
    exact (norm_add_le _ _).trans (add_le_add (inner_selected M S j k) (inner_selected M Sᶜ j k))
  simpa only [gap, Real.sq_sqrt (selected_nonneg _ _ _), hs, Complex.sq_norm]
    using scalar_gap (norm_nonneg _) h

omit [Fintype I] in
theorem gap_symm (M : Matrix B I ℂ) (j k : I) : gap M j k = gap M k j := by
  simp only [gap, ← gram_symm M j k, Complex.normSq_conj, mul_comm]

omit [Fintype I] in
@[simp]
theorem gap_diag (M : Matrix B I ℂ) (j : I) : gap M j j = 0 := by
  simp [gap, ← colMass_eq]

variable [LinearOrder B] [LinearOrder I]

omit [Fintype I] in
theorem gap_nonneg (M : Matrix B I ℂ) (j k : I) : 0 ≤ gap M j k := by
  rcases lt_trichotomy j k with h | rfl | h
  · exact (colMass_nonneg (wedge M) ⟨(j,k),h⟩).trans_eq (wedge_column M _)
  · simp
  · rw [gap_symm]
    exact (colMass_nonneg (wedge M) ⟨(k,j),h⟩).trans_eq (wedge_column M _)

theorem gap_sum (M : Matrix B I ℂ) (j : I) : ∑ k, gap M j k ≤ mass (wedge M) := by
  let f := fun (i k : I) => if i = j then gap M i k else 0
  have h := sum_pairs f (by simp [f])
  have h' : ∑ i, ∑ k, f i k = ∑ k, gap M j k := by simp [f]
  rw [← h', h]
  change _ ≤ ∑ p : Pair I, colMass (wedge M) p
  refine sum_le_sum fun p _ => ?_
  rw [wedge_column]
  let a := p.val.1
  let b := p.val.2
  change f a b + f b a ≤ gap M a b
  have hne : a ≠ b := p.property.ne
  by_cases ha : a = j
  · simp [f, ha, show b ≠ j by exact fun hb => hne (ha.trans hb.symm)]
  by_cases hb : b = j
  · simp only [f, ite_eq_right ha, ite_eq_left hb, zero_add, gap_symm M b a, le_refl]
  simp [f, ha, hb, gap_nonneg]

theorem distinguish (M : Matrix B I ℂ) (S : Finset B) (j : I)
    {p : ℝ} (hp : 0 ≤ p) (h : colMass M j = p * mass M) :
    |selected M S j - p * ∑ k, selected M S k| ≤ √p * √(mass (wedge M)) := by
  rcases (mass_nonneg M).eq_or_lt with hm | hm
  · rw [(mass_eq_zero _).mp hm.symm]
    simp [selected, mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  let z := fun k => selected M S j * colMass M k - colMass M j * selected M S k
  have hs : ∑ k, z k = (selected M S j - p * ∑ k, selected M S k) * mass M := by
    simp only [z, sum_sub_distrib, ← mul_sum, h, show ∑ k, colMass M k = mass M from rfl]
    ring
  let w := fun k => colMass M j * colMass M k
  have hw (k : I) : 0 ≤ w k := mul_nonneg (colMass_nonneg M _) (colMass_nonneg M _)
  have hw' : ∑ k, w k = p * mass M ^ 2 := by
    simp only [w, ← mul_sum, h, show ∑ k, colMass M k = mass M from rfl]
    ring
  apply le_of_mul_le_mul_right _ hm
  rw [← abs_of_pos hm] -- keep the first mass factor inside an absolute value
  rw [← abs_mul, ← hs, abs_of_pos hm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ k, |z k| ≤ ∑ k, √(gap M j k) * √(w k) := by
      refine sum_le_sum fun k _ => ?_
      rw [← Real.sqrt_mul (gap_nonneg M j k)]
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs]
      exact pair_bound M S j k
    _ ≤ √(∑ k, gap M j k) * √(∑ k, w k) :=
      Real.sum_sqrt_mul_sqrt_le _ (gap_nonneg M j) hw
    _ ≤ √(mass (wedge M)) * √(∑ k, w k) :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (gap_sum M j)) (Real.sqrt_nonneg _)
    _ = _ := by rw [hw', Real.sqrt_mul hp, Real.sqrt_sq hm.le]; ring

end Monitored.Local
