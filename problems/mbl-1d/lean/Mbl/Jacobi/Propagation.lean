module

public import Mbl.Jacobi.Modes

/-!
# Propagating and testing the weighted spectral entries

After the first two diagonals have been controlled, the commutation equation
bounds all weighted entries. Multiplication of the spectral data by λ − c
preserves these bounds up to a constant factor. Choosing c successively at
all but one eigenvalue and taking a trace isolates that eigenvalue times
its product of level differences. This argument has no inverse powers of
the hopping and does not require an upper bound on the spectral weights.
-/

@[expose] public section
noncomputable section

open Finset

namespace Mbl.Jacobi.Modes

variable {n : ℕ} {A : Chain n} {M r : ℝ}

/-- Common cost of a one-site propagation and a linear spectral factor. -/
def cost (M : ℝ) := 6 * M ^ 2

lemma one_le_cost (hM : 1 ≤ M) : 1 ≤ cost M := by
  unfold cost
  linarith [show 1 ≤ M ^ 2 from one_le_pow₀ hM]

private lemma mul_bound {x y : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ r) :
    |x * y| ≤ M * r := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private lemma sq_bound {x y : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ r) :
    |x ^ 2 * y| ≤ M ^ 2 * r := by
  apply mul_bound _ hy
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hx _

private lemma grow (hM : 1 ≤ M) (hr : 0 ≤ r) :
    r ≤ M ^ 2 * r ∧ M * r ≤ M ^ 2 * r := by
  have h1 := le_mul_of_one_le_left hr hM
  have h2 := le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hM) hr) hM
  rw [← mul_assoc, ← sq] at h2
  exact ⟨h1.trans h2, h2⟩

variable (S : Modes A) (d : Fin n → ℝ)

/-- A common upper bound for the weighted entries in the physical interval. -/
def EntryBound (r : ℝ) : Prop :=
  ∀ i j, 1 ≤ i → i ≤ j → j ≤ n → |S.weighted d i j| ≤ r

/-- Control the entire upper triangle from the diagonal and one edge
per site. Propagate in the last site of the interval. -/
theorem propagate (hM : Bounded A M) (hr : 0 ≤ r)
    (hdiag : ∀ i, 1 ≤ i → i ≤ n → |S.entry d i i| ≤ r)
    (hedge : ∀ i, 1 ≤ i → i + 1 ≤ n → |A.t i * S.entry d i (i + 1)| ≤ r) :
    S.EntryBound d (cost M ^ n * r) := by
  have hprop (k : ℕ) (hk : k ≤ n) :
      ∀ i j, 1 ≤ i → i ≤ j → j ≤ k → |S.weighted d i j| ≤ cost M ^ k * r := by
    induction k with
    | zero => intro i j hi hij hj; omega
    | succ k ih =>
      have hc := one_le_cost hM.one
      have hbase := le_mul_of_one_le_left hr (show 1 ≤ cost M ^ (k + 1) from one_le_pow₀ hc)
      have hprev := ih (by omega)
      let u := cost M ^ k * r
      have hu : 0 ≤ u := mul_nonneg (pow_nonneg (zero_le_one.trans hc) k) hr
      intro i j hi hij hj
      by_cases h : j ≤ k
      · exact (hprev i j hi hij h).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (by omega)) hr)
      have he : j = k + 1 := by omega
      subst j
      by_cases hii : i = k + 1
      · rw [hii, weighted_diag]
        exact (hdiag _ (by omega) hk).trans hbase
      by_cases hik : i = k
      · subst i
        rw [weighted_edge]
        exact (hedge _ hi hk).trans hbase
      have hlt : i < k := by omega
      have hl : |S.weighted d (i - 1) k| ≤ u := by
        by_cases h1 : i = 1
        · simp [h1, hu]
        exact hprev _ _ (by omega) (by omega) le_rfl
      have hv := (abs_sub _ _).trans (add_le_add (hM.diag i hi (by omega))
        (hM.diag k (by omega) (by omega)))
      have h1 := abs_le.mp (mul_bound hv (hprev i k hi hlt.le le_rfl))
      have h2 := abs_le.mp hl
      have h3 := abs_le.mp (sq_bound (hM.edge i (by omega))
        (hprev (i + 1) k (by omega) hlt le_rfl))
      have h4 := abs_le.mp (sq_bound (hM.edge (k - 1) (by omega))
        (hprev i (k - 1) hi (by omega) (by omega)))
      rw [S.propagate_identity d hi hlt (by omega), pow_succ' (cost M) k, mul_assoc (cost M)]
      change _ ≤ cost M * u
      rw [abs_le]
      obtain ⟨ha, hb⟩ := grow hM.one hu
      unfold u at *
      change -(6 * M ^ 2 * (cost M ^ k * r)) ≤ _ ∧ _ ≤ 6 * M ^ 2 * (cost M ^ k * r)
      constructor <;> linarith
  exact hprop n le_rfl

private lemma weighted_shift (c : ℝ) (i j : ℕ) :
    S.weighted (fun a => (S.e a - c) * d a) i j =
      S.weighted (fun a => S.e a * d a) i j - c * S.weighted d i j := by
  simp only [weighted, entry, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  ring

/-- Hopping factors on a path convert a step towards its center to a
squared hopping, and a step away from the center to coefficient one. -/
theorem shift_bound (hM : Bounded A M) (hr : 0 ≤ r) (h : S.EntryBound d r)
    {c : ℝ} (hc : |c| ≤ 3 * M) :
    S.EntryBound (fun a => (S.e a - c) * d a) (cost M * r) := by
  intro i j hi hij hj
  have hl (k : ℕ) (hk : i ≤ k) (hn : k ≤ n) : |S.weighted d (i - 1) k| ≤ r := by
    by_cases h1 : i = 1
    · simp [h1, hr]
    exact h _ _ (by omega) (by omega) hn
  have hu : |S.weighted d i (j + 1)| ≤ r := by
    by_cases he : j = n
    · simp [he, hr]
    exact h _ _ hi (by omega) (by omega)
  have h1 := abs_le.mp (mul_bound (hM.diag j (by omega) hj) (h i j hi hij hj))
  have h2 := abs_le.mp (mul_bound hc (h i j hi hij hj))
  have h3 := abs_le.mp hu
  obtain ⟨ha, hb⟩ := grow hM.one hr
  rw [weighted_shift, cost, abs_le]
  rcases hij.eq_or_lt with he | hlt
  · subst j
    have h4 := abs_le.mp (hl i le_rfl hj)
    rw [diag_weighted _ _ hi hj]
    constructor <;> linarith
  · have h4 := abs_le.mp (sq_bound (hM.edge (j - 1) (by omega))
      (h i (j - 1) hi (by omega) (by omega)))
    rw [right_weighted _ _ hlt hj]
    constructor <;> linarith

/-- Repeated multiplication by the linear factors of a polynomial with
roots among the eigenvalues. -/
theorem polynomial_bound (hM : Bounded A M) (hr : 0 ≤ r) (h : S.EntryBound d r)
    (s : Finset (Fin n)) :
    S.EntryBound (fun a => (∏ b ∈ s, (S.e a - S.e b)) * d a) (cost M ^ s.card * r) := by
  induction s using Finset.induction with
  | empty => simpa
  | @insert b s hb ih =>
    have hu := mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_cost hM.one)) s.card) hr
    simpa only [prod_insert hb, card_insert_of_notMem hb, pow_succ', mul_assoc] using
      S.shift_bound _ hM hu ih (S.energy_bound hM b)

/-- Sum of the diagonal entries in the original coordinate basis. -/
lemma trace_eq : (∑ i : Fin n, S.entry d (i.val + 1) (i.val + 1)) = ∑ a, d a := by
  simp only [entry, mul_assoc, ← sq]
  rw [sum_comm]
  simp only [← mul_sum, S.unit, mul_one]

/-- The derivative of the monic characteristic polynomial at a listed
eigenvalue, written as a product of level differences. -/
def separation (a : Fin n) := ∏ b ∈ univ.erase a, (S.e a - S.e b)

/-- Test the weighted entry bound against all but one linear factor.
Taking the trace singles out the remaining eigenvalue. -/
theorem isolate (hM : Bounded A M) (hr : 0 ≤ r) (h : S.EntryBound d r)
    (a : Fin n) :
    |S.separation a * d a| ≤ n * (cost M ^ n * r) := by
  let s := univ.erase a
  let f (b) := (∏ k ∈ s, (S.e b - S.e k)) * d b
  have hf : ∑ b, f b = S.separation a * d a := by
    refine (sum_eq_single_of_mem a (mem_univ a) ?_).trans rfl
    intro b _ hb
    have hz : (∏ k ∈ s, (S.e b - S.e k)) = 0 :=
      prod_eq_zero (mem_erase.mpr ⟨hb, mem_univ _⟩) (sub_self _)
    simp [f, hz]
  have hs : s.card ≤ n := by simpa using (card_le_univ s)
  have hp := S.polynomial_bound d hM hr h s
  rw [← hf, ← S.trace_eq]
  calc
    _ ≤ ∑ i : Fin n, |S.entry f (i.val + 1) (i.val + 1)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n, cost M ^ n * r := by
      refine sum_le_sum fun i _ => ?_
      rw [← weighted_diag]
      exact (hp _ _ (by omega) le_rfl i.isLt).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_cost hM.one) hs) hr)
    _ = _ := by simp [nsmul_eq_mul]

end Mbl.Jacobi.Modes
