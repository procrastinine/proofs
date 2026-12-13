module

public import Mbl.Jacobi.ResponseTrace
public import Mbl.Jacobi.Propagation

/-!
# Recovery from two diagonals on exterior intervals

Weight each matrix entry by the product of the intervening hoppings.
Commutation on an open exterior interval bounds all weighted entries
up to and including its inner endpoint. Both sides are recovered
without dividing by a single hopping.
-/

@[expose] public section
noncomputable section

open Finset

namespace Mbl.Jacobi.Chain

variable {n : ℕ} {A : Chain n} {i j x y : ℕ} {M b : ℝ}
    {B : ℕ → ℕ → ℝ}

/-- Signed product of hoppings on a segment. -/
def segment (A : Chain n) (i j : ℕ) := ∏ k ∈ Ico i j, A.t k

/-- Extension of the weighted spectral entries to arbitrary matrices. -/
def scale (A : Chain n) (B : ℕ → ℕ → ℝ) (i j : ℕ) := A.segment i j * B i j

lemma scale_entry (S : Modes A) (d : Fin n → ℝ) : A.scale (S.entry d) = S.weighted d := rfl

lemma segment_right (A : Chain n) (h : i ≤ j) :
    A.segment i (j+1) = A.segment i j * A.t j := prod_Ico_succ_top h A.t

lemma segment_left (A : Chain n) (h : i < j) :
    A.segment i j = A.t i * A.segment (i+1) j := prod_eq_prod_Ico_succ_bot h A.t

lemma scale_zero (A : Chain n) (B : ℕ → ℕ → ℝ) (hj : 0 < j) : A.scale B 0 j = 0 := by
  rw [scale, A.segment_left hj, A.left, zero_mul, zero_mul]

lemma scale_end (A : Chain n) (B : ℕ → ℕ → ℝ) (hi : i ≤ n) : A.scale B i (n+1) = 0 := by
  rw [scale, A.segment_right hi, A.right, mul_zero, zero_mul]

lemma scale_step (hi : 1 ≤ i) (hij : i < j) (h : A.commutator B i j = 0) :
    A.scale B i (j+1) - A.scale B (i-1) j =
      (A.v i - A.v j) * A.scale B i j +
        A.t i ^ 2 * A.scale B (i+1) j - A.t (j-1) ^ 2 * A.scale B i (j-1) := by
  have h1 : A.scale B (i-1) j = A.segment i j * (A.t (i-1) * B (i-1) j) := by
    rw [scale, A.segment_left (by omega : i-1 < j), Nat.sub_add_cancel hi]
    ring
  have h2 : A.t i ^ 2 * A.scale B (i+1) j = A.segment i j * (A.t i * B (i+1) j) := by
    rw [scale, A.segment_left hij]
    ring
  have h3 : A.t (j-1) ^ 2 * A.scale B i (j-1) = A.segment i j * (A.t (j-1) * B i (j-1)) := by
    have ht : A.segment i j = A.segment i (j-1) * A.t (j-1) := by
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ j)] using A.segment_right (by omega : i ≤ j-1)
    rw [scale, ht]
    ring
  rw [h1, h2, h3, scale, scale, A.segment_right hij.le]
  rw [commutator, action, action] at h
  linear_combination -A.segment i j * h

private lemma step_bound (hM : Bounded A M) (hb : 0 ≤ b)
    (hi : 1 ≤ i) (hij : i < j) (hn : j ≤ n) (h : A.commutator B i j = 0)
    (h0 : |A.scale B i j| ≤ b) (h1 : |A.scale B (i+1) j| ≤ b)
    (h2 : |A.scale B i (j-1)| ≤ b) :
    |A.scale B i (j+1) - A.scale B (i-1) j| ≤ 4 * M^2 * b := by
  have hm := hM.one
  have hm' : 0 ≤ M := zero_le_one.trans hm
  have hv := (abs_sub ..).trans (add_le_add (hM.diag i hi (by omega)) (hM.diag j (by omega) hn))
  have ht (l : ℕ) (hl : l ≤ n) : |A.t l ^ 2| ≤ M ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM.edge l hl) _
  rw [scale_step hi hij h]
  refine (abs_sub ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
  simp only [abs_mul]
  refine (add_le_add (add_le_add (mul_le_mul hv h0 (abs_nonneg _) (by positivity))
    (mul_le_mul (ht i (by omega)) h1 (abs_nonneg _) (by positivity)))
    (mul_le_mul (ht (j-1) (by omega)) h2 (abs_nonneg _) (by positivity))).trans ?_
  have hm2 : M ≤ M ^ 2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hm2 hb]

private lemma one_side {u v : ℝ} (hm : 1 ≤ M) (hb : 0 ≤ b)
    (h : |u - v| ≤ 4 * M^2 * b) (hv : |v| ≤ b) : |u| ≤ Modes.cost M * b := by
  have hh := (abs_add_le (u-v) v).trans (add_le_add h hv)
  rw [sub_add_cancel] at hh
  unfold Modes.cost
  linarith [le_mul_of_one_le_left hb (one_le_pow₀ hm (n := 2))]


/-- A single induction advances from both endpoints. The commutator
may be arbitrary as soon as one index lies in the closed middle interval. -/
theorem exterior (hM : Bounded A M) (hb : 0 ≤ b)
    (hdiag : ∀ i, 1 ≤ i → i ≤ n → |B i i| ≤ b)
    (hedge : ∀ i, 1 ≤ i → i+1 ≤ n → |A.t i * B i (i+1)| ≤ b)
    (hcomm : ∀ i j, 1 ≤ i → i < j → j ≤ n → j < x ∨ y < i → A.commutator B i j = 0)
    (hi : 1 ≤ i) (hij : i ≤ j) (hn : j ≤ n) (he : j ≤ x ∨ y ≤ i) :
    |A.scale B i j| ≤ Modes.cost M ^ n * b := by
  have hstep (k : ℕ) : ∀ i j, 1 ≤ i → i ≤ j → j ≤ n →
      (j ≤ x ∧ j ≤ k) ∨ (y ≤ i ∧ n+1 ≤ k+i) →
      |A.scale B i j| ≤ Modes.cost M ^ k * b := by
    induction k with
    | zero => intro i j hi hij hn he; omega
    | succ k ih =>
      intro i j hi hij hn he
      have hc := Modes.one_le_cost hM.one
      have hbase := le_mul_of_one_le_left hb (show 1 ≤ Modes.cost M ^ (k+1) from one_le_pow₀ hc)
      rcases hij.eq_or_lt with rfl | hlt
      · simpa [scale, segment] using (hdiag i hi hn).trans hbase
      by_cases h : j = i+1
      · subst j
        simpa [scale, segment] using (hedge i hi hn).trans hbase
      let r := Modes.cost M ^ k * b
      have hr : 0 ≤ r := mul_nonneg (pow_nonneg (zero_le_one.trans hc) _) hb
      rw [pow_succ', mul_assoc]
      rcases he with he | he
      · have hi' : i < j-1 := by omega
        have hh := step_bound hM hr hi hi' (by omega)
          (hcomm _ _ hi hi' (by omega) (Or.inl (by omega)))
          (ih _ _ hi hi'.le (by omega) (Or.inl (by omega)))
          (ih _ _ (by omega) hi' (by omega) (Or.inl (by omega)))
          (ih _ _ hi (by omega) (by omega) (Or.inl (by omega)))
        rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hh
        refine one_side hM.one hr hh ?_
        by_cases h1 : i = 1
        · rw [h1, Nat.sub_self, scale_zero _ _ (by omega), abs_zero]
          exact hr
        · exact ih _ _ (by omega) (by omega) (by omega) (Or.inl (by omega))
      · have hi' : i+1 < j := by omega
        have hh := step_bound hM hr (by omega : 1 ≤ i+1) hi' hn
          (hcomm _ _ (by omega) hi' hn (Or.inr (by omega)))
          (ih _ _ (by omega) hi'.le hn (Or.inr (by omega)))
          (ih _ _ (by omega) hi' hn (Or.inr (by omega)))
          (ih _ _ (by omega) (by omega) (by omega) (Or.inr (by omega)))
        rw [Nat.add_sub_cancel, abs_sub_comm] at hh
        refine one_side hM.one hr hh ?_
        rcases hn.eq_or_lt with rfl | hj
        · rw [scale_end _ _ hi'.le, abs_zero]
          exact hr
        · exact ih _ _ (by omega) (by omega) hj (Or.inr (by omega))
  exact hstep n i j hi hij hn (by omega)

/-- Combine recovery of a weighted entry with a prior bound proportional
to the very same product of hoppings. This is valid also for zero weights. -/
lemma remove_weight {r v : ℝ}
    (h : |A.scale B i j| ≤ r) (h' : |B i j| ≤ v * |A.segment i j|) (hv : 0 ≤ v) :
    |B i j| ^ 2 ≤ v * r := by
  rw [scale, abs_mul] at h
  rw [sq]
  exact (mul_le_mul_of_nonneg_right h' (abs_nonneg _)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h hv)

end Mbl.Jacobi.Chain
