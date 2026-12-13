module

public import Mbl.Jacobi.Exterior
public import Mbl.Jacobi.FullGreen

/-!
# A product of hoppings in a spectral projection

To project onto a single eigenvalue, multiply the linear factors
corresponding to all the others. An entry between two sites acquires
a factor of each intervening hopping. Only the product of spectral
separations at the selected eigenvalue is lost in normalization.
-/

@[expose] public section
noncomputable section

open Finset

namespace Mbl.Jacobi

variable {n : ℕ} {A : Chain n} {M L : ℝ} {i j l : ℕ}

namespace Chain

lemma segment_empty (A : Chain n) (h : j ≤ i) : A.segment i j = 1 := by
  rw [segment, Ico_eq_empty_of_le h, prod_empty]

lemma segment_split (A : Chain n) (h : i ≤ j) (h' : j ≤ l) :
    A.segment i l = A.segment i j * A.segment j l := (prod_Ico_consecutive A.t h h').symm

lemma segment_bound (hM : Bounded A M) (hn : j ≤ n) (i : ℕ) : |A.segment i j| ≤ M^n := by
  rw [segment, abs_prod]
  refine (prod_le_prod₀ (g := fun _ => M) (fun _ _ => abs_nonneg _)
    (fun l hl => hM.edge l ((mem_Ico.mp hl).2.le.trans hn))).trans ?_
  rw [prod_const, Nat.card_Ico]
  exact pow_le_pow_right₀ hM.one (by omega)

lemma segment_prev (hM : Bounded A M) (hi : 1 ≤ i) (hn : i ≤ n) (j : ℕ) :
    |A.t (i-1)| * |A.segment (i-1) j| ≤ M^2 * |A.segment i j| := by
  have hm := hM.one
  have ht := hM.edge (i-1) (by omega)
  rcases le_or_gt i j with h | h
  · rw [A.segment_left (show i-1 < j by omega), Nat.sub_add_cancel hi, abs_mul,
      ← mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht _) (abs_nonneg _)
  · rw [A.segment_empty (show j ≤ i-1 by omega), A.segment_empty h.le, abs_one, mul_one, mul_one]
    exact ht.trans (by nlinarith)

lemma segment_next (hM : Bounded A M) (hn : i ≤ n) (j : ℕ) :
    |A.t i| * |A.segment (i+1) j| ≤ M^2 * |A.segment i j| := by
  have hm := hM.one
  rcases lt_or_ge i j with h | h
  · rw [← abs_mul, ← A.segment_left h]
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hm)
  · rw [A.segment_empty (show j ≤ i+1 by omega), A.segment_empty h, abs_one, mul_one, mul_one]
    exact (hM.edge i hn).trans (by nlinarith)

end Chain

namespace Modes

variable (S : Modes A)

private lemma factor_entry (a : Fin n) (w : Fin n → ℝ) (hi : 1 ≤ i) (hn : i ≤ n) (j : ℕ) :
    S.entry (fun b => (S.e b - S.e a) * w b) i j =
      (A.v i - S.e a) * S.entry w i j + A.t (i-1) * S.entry w (i-1) j +
        A.t i * S.entry w (i+1) j := by
  simp only [entry, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  linear_combination (w b * S.u b j) * S.eigen b i hi hn

private lemma factor_bound (hM : Bounded A M) (a : Fin n) (w : Fin n → ℝ)
    {r : ℝ} (hr : 0 ≤ r) (hw : ∀ i, |S.entry w i j| ≤ r * |A.segment i j|) (i : ℕ) :
    |S.entry (fun b => (S.e b - S.e a) * w b) i j| ≤ cost M * r * |A.segment i j| := by
  have hm := hM.one
  have hc := zero_le_one.trans (one_le_cost hm)
  by_cases hi : i = 0 ∨ n < i
  · simp only [entry, S.outside _ i hi, mul_zero, zero_mul, sum_const_zero, abs_zero]
    positivity
  have hv : |A.v i - S.e a| ≤ 4 * M^2 := (abs_sub ..).trans
    ((add_le_add (hM.diag i (by omega) (by omega)) (S.energy_bound hM a)).trans (by nlinarith))
  have ht (l k : ℕ) (hh : |A.t l| * |A.segment k j| ≤ M^2 * |A.segment i j|) :
      |A.t l * S.entry w k j| ≤ M^2 * r * |A.segment i j| := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (hw k) (abs_nonneg _)).trans ?_
    rw [mul_left_comm, mul_comm (M^2) r, mul_assoc]
    exact mul_le_mul_of_nonneg_left hh hr
  rw [S.factor_entry a w (by omega) (by omega) j]
  have h0 : |(A.v i - S.e a) * S.entry w i j| ≤ 4 * M^2 * (r * |A.segment i j|) := by
    rw [abs_mul]
    exact mul_le_mul hv (hw i) (abs_nonneg _) (by positivity)
  have h1 := ht _ _ (Chain.segment_prev hM (by omega : 1 ≤ i) (by omega) j)
  have h2 := ht _ _ (Chain.segment_next hM (by omega : i ≤ n) j)
  refine (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans (add_le_add h0 h1)) h2).trans_eq ?_)
  unfold cost
  ring

lemma polynomial_entry (hM : Bounded A M) (s : Finset (Fin n)) (i j : ℕ) :
    |S.entry (fun a => ∏ b ∈ s, (S.e a - S.e b)) i j| ≤
      cost M ^ s.card * |A.segment i j| := by
  induction s using Finset.induction_on generalizing i with
  | empty =>
    simp only [prod_empty, card_empty, pow_zero, one_mul, entry]
    by_cases hi : i = 0 ∨ n < i
    · simp [S.outside _ i hi, abs_nonneg]
    rw [S.complete i j (by omega) (by omega)]
    split
    · subst j; simp [Chain.segment]
    · rw [abs_zero]; exact abs_nonneg _
  | @insert a s ha ih =>
    simp only [prod_insert ha, card_insert_of_notMem ha, pow_succ']
    exact S.factor_bound hM a _ (pow_nonneg (zero_le_one.trans (one_le_cost hM.one)) _) ih i

/-- Decay of each spectral projection, normalized by a single product
of gaps at its eigenvalue. -/
lemma projection_segment (hM : Bounded A M) (hL : 0 ≤ L) (a : Fin n)
    (ha : 1 ≤ L * |S.separation a|) (i j : ℕ) :
    |S.projection i j a| ≤ L * cost M ^ n * |A.segment i j| := by
  have hh := S.polynomial_entry hM (univ.erase a) i j
  rw [entry, sum_eq_single a (fun b _ h => by
    rw [prod_eq_zero (mem_erase.mpr ⟨h, mem_univ _⟩) (by rw [sub_self]), zero_mul, zero_mul])
    (fun h => False.elim (h (mem_univ _))), mul_assoc, abs_mul] at hh
  have hc := pow_le_pow_right₀ (one_le_cost hM.one) (show (univ.erase a).card ≤ n by
    simpa only [Fintype.card_fin] using card_le_univ (univ.erase a))
  refine (le_mul_of_one_le_left (abs_nonneg _) ha).trans ?_
  rw [mul_assoc, mul_assoc L]
  exact mul_le_mul_of_nonneg_left
    (hh.trans (mul_le_mul_of_nonneg_right hc (abs_nonneg _))) hL

end Modes

end Mbl.Jacobi
