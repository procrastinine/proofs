module

public import Mbl.Jacobi.Resolvent
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Weighted entries of a spectral multiplier on a path

For sites i ≤ j multiply the (i,j) entry by the product of the hopping
coefficients between them. The equations for these entries involve no
division. They propagate bounds from the diagonal and the first
off-diagonal to all distances, even when hopping coefficients vanish.
-/

@[expose] public section
noncomputable section

open Finset

namespace Mbl.Jacobi

variable {n : ℕ} {A : Chain n}

/-- A real orthonormal eigenbasis on sites 1 through n, extended by zero
outside the interval. The index a labels the eigenvectors. -/
structure Modes (A : Chain n) where
  e : Fin n → ℝ
  u : Fin n → ℕ → ℝ
  outside : ∀ a i, i = 0 ∨ n < i → u a i = 0
  orthogonal : ∀ a b, ∑ i : Fin n, u a (i.val + 1) * u b (i.val + 1) =
    if a = b then 1 else 0
  complete : ∀ i j, 1 ≤ i → i ≤ n →
    ∑ a, u a i * u a j = if i = j then 1 else 0
  eigen : ∀ a i, 1 ≤ i → i ≤ n →
    e a * u a i = A.v i * u a i + A.t (i - 1) * u a (i - 1) + A.t i * u a (i + 1)

namespace Modes

variable (S : Modes A) (d : Fin n → ℝ) {i j : ℕ}

lemma unit (a : Fin n) : ∑ i : Fin n, S.u a (i.val + 1) ^ 2 = 1 := by
  simpa only [sq, eq_self, ite_true] using S.orthogonal a a

/-- The eigenvalue bound follows by testing the equation where the
absolute value of the eigenvector is largest. -/
theorem energy_bound {M : ℝ} (hM : Bounded A M) (a : Fin n) : |S.e a| ≤ 3 * M := by
  let f := fun i : Fin n => |S.u a (i.val + 1)|
  obtain ⟨i, _, hmax⟩ := exists_max_image univ f ⟨a, mem_univ _⟩
  have hmax' (k : ℕ) : |S.u a k| ≤ f i := by
    by_cases hk : k = 0 ∨ n < k
    · rw [S.outside a k hk, abs_zero]
      exact abs_nonneg _
    · have h := hmax ⟨k - 1, by omega⟩ (mem_univ _)
      unfold f at h
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using h
  have hp : 0 < f i := by
    by_contra! h
    have hz (r : Fin n) : S.u a (r.val + 1) = 0 :=
      abs_nonpos_iff.mp ((hmax r (mem_univ _)).trans h)
    have h := S.unit a
    simp [hz] at h
  apply le_of_mul_le_mul_right _ hp
  have hterm (x : ℝ) (hx : |x| ≤ M) (k : ℕ) :
      |x * S.u a k| ≤ M * f i := by
    rw [abs_mul]
    exact mul_le_mul hx (hmax' k) (abs_nonneg _) (zero_le_one.trans hM.one)
  let j := i.val + 1
  have hj : j ≤ n := i.isLt
  have h := S.eigen a j (by unfold j; omega) hj
  change |S.e a| * |S.u a j| ≤ _
  rw [← abs_mul, h]
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add (hterm _ (hM.diag j (by unfold j; omega) hj) _)
      (hterm _ (hM.edge _ (by omega)) _))) (hterm _ (hM.edge _ hj) _)).trans ?_)
  ring_nf
  exact le_rfl

/-- The (i,j) entry of the symmetric matrix with eigenvalues d in this
eigenbasis. -/
def entry (i j : ℕ) := ∑ a, d a * S.u a i * S.u a j

/-- The entry multiplied by every hopping along the path from i to j.
Only the upper triangle is used. -/
def weighted (i j : ℕ) := (∏ k ∈ Ico i j, A.t k) * S.entry d i j

lemma entry_symm (i j : ℕ) : S.entry d i j = S.entry d j i := by
  exact sum_congr rfl fun a _ => mul_right_comm _ _ _

@[simp] lemma weighted_diag (i : ℕ) : S.weighted d i i = S.entry d i i := by
  simp [weighted]

@[simp] lemma weighted_edge (i : ℕ) : S.weighted d i (i + 1) = A.t i * S.entry d i (i + 1) := by
  simp [weighted]

@[simp] lemma weighted_zero (j : ℕ) : S.weighted d 0 j = 0 := by
  simp [weighted, entry, S.outside _ _ (Or.inl rfl)]

@[simp] lemma weighted_end (i : ℕ) : S.weighted d i (n + 1) = 0 := by
  simp [weighted, entry, S.outside _ _ (Or.inr (Nat.lt_succ_self n))]

private lemma right_entry (i : ℕ) (hj : 1 ≤ j) (hn : j ≤ n) :
    S.entry (fun a => S.e a * d a) i j =
      A.v j * S.entry d i j + A.t (j - 1) * S.entry d i (j - 1) +
      A.t j * S.entry d i (j + 1) := by
  simp only [entry, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  linear_combination d a * S.u a i * S.eigen a j hj hn

private lemma left_entry (j : ℕ) (hi : 1 ≤ i) (hn : i ≤ n) :
    S.entry (fun a => S.e a * d a) i j =
      A.v i * S.entry d i j + A.t (i - 1) * S.entry d (i - 1) j +
      A.t i * S.entry d (i + 1) j := by
  rw [entry_symm, right_entry _ _ _ hi hn, S.entry_symm d j i, S.entry_symm d j (i - 1),
    S.entry_symm d j (i + 1)]

theorem right_weighted (hij : i < j) (hn : j ≤ n) :
    S.weighted (fun a => S.e a * d a) i j =
      A.v j * S.weighted d i j + A.t (j - 1) ^ 2 * S.weighted d i (j - 1) +
      S.weighted d i (j + 1) := by
  have h : (∏ k ∈ Ico i j, A.t k) = (∏ k ∈ Ico i (j - 1), A.t k) * A.t (j - 1) := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ j)] using
      prod_Ico_succ_top (show i ≤ j - 1 by omega) A.t
  unfold weighted
  rw [S.right_entry d i (by omega) hn, prod_Ico_succ_top hij.le, h]
  ring

theorem left_weighted (hi : 1 ≤ i) (hij : i < j) (hn : j ≤ n) :
    S.weighted (fun a => S.e a * d a) i j =
      A.v i * S.weighted d i j + S.weighted d (i - 1) j +
      A.t i ^ 2 * S.weighted d (i + 1) j := by
  unfold weighted
  rw [S.left_entry d j hi (hij.le.trans hn), prod_eq_prod_Ico_succ_bot
    (by omega : i - 1 < j), Nat.sub_add_cancel hi, prod_eq_prod_Ico_succ_bot hij]
  ring

theorem diag_weighted (hi : 1 ≤ i) (hn : i ≤ n) :
    S.weighted (fun a => S.e a * d a) i i =
      A.v i * S.weighted d i i + S.weighted d (i - 1) i + S.weighted d i (i + 1) := by
  have h : S.weighted d (i - 1) i = A.t (i - 1) * S.entry d (i - 1) i := by
    simpa only [Nat.sub_add_cancel hi] using S.weighted_edge d (i - 1)
  rw [weighted_diag, weighted_diag, h, weighted_edge, S.right_entry d i hi hn,
    S.entry_symm d i (i - 1)]

/-- Commuting the spectral multiplier with the tridiagonal matrix makes
every term on the right use a strictly smaller last site. -/
theorem propagate_identity (hi : 1 ≤ i) (hij : i < j) (hn : j ≤ n) :
    S.weighted d i (j + 1) =
      (A.v i - A.v j) * S.weighted d i j + S.weighted d (i - 1) j +
      A.t i ^ 2 * S.weighted d (i + 1) j - A.t (j - 1) ^ 2 * S.weighted d i (j - 1) := by
  linear_combination S.left_weighted d hi hij hn - S.right_weighted d hij hn

end Modes

end Mbl.Jacobi
