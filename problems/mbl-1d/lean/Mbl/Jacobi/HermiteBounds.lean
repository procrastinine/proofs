module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Coefficient bounds for polynomial interpolation

In the signed frequency argument the number of nodes is the volume.
Multiplying out a product of linear factors one at a time costs a
constant per node, which keeps the overall loss exponential in volume.
-/

@[expose] public section
noncomputable section

open Finset Polynomial

namespace Mbl.Jacobi.Hermite

/-- Bound every coefficient, including coefficients above the degree. -/
def Bound (p : ℝ[X]) (b : ℝ) : Prop := ∀ j, |p.coeff j| ≤ b

/-- Bound the first k coefficients. -/
def Early (p : ℝ[X]) (k : ℕ) (b : ℝ) : Prop := ∀ j < k, |p.coeff j| ≤ b

variable {ι : Type*} {p q : ℝ[X]} {b c a M : ℝ} {k : ℕ}

lemma Bound.nonneg (h : Bound p b) : 0 ≤ b := (abs_nonneg _).trans (h 0)

lemma Bound.mono (h : Bound p b) (hbc : b ≤ c) : Bound p c := fun j => (h j).trans hbc

lemma Bound.early (h : Bound p b) (k : ℕ) : Early p k b := fun j _ => h j

lemma Early.mono (h : Early p k b) (hbc : b ≤ c) : Early p k c :=
  fun j hj => (h j hj).trans hbc

lemma Bound.zero (hb : 0 ≤ b) : Bound 0 b := by
  intro j
  simpa only [coeff_zero, abs_zero] using hb

lemma Bound.constant (ha : |a| ≤ b) : Bound (C a) b := by
  intro j
  rw [coeff_C]
  split
  · exact ha
  · rw [abs_zero]
    exact (abs_nonneg _).trans ha

lemma Bound.one : Bound 1 1 := by
  simpa only [map_one, abs_one] using (Bound.constant (a := 1) (b := |1|) le_rfl)

lemma Bound.add (hp : Bound p b) (hq : Bound q c) : Bound (p + q) (b + c) := by
  intro j
  rw [coeff_add]
  exact (abs_add_le ..).trans (add_le_add (hp j) (hq j))

lemma Bound.sum {s : Finset ι} {f : ι → ℝ[X]} (h : ∀ i ∈ s, Bound (f i) b) :
    Bound (∑ i ∈ s, f i) (s.card * b) := by
  intro j
  rw [finsetSum_coeff]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i hi => h i hi j).trans_eq
    (by rw [sum_const, nsmul_eq_mul]))

lemma Early.sum {s : Finset ι} {f : ι → ℝ[X]} (h : ∀ i ∈ s, Early (f i) k b) :
    Early (∑ i ∈ s, f i) k (s.card * b) := by
  intro j hj
  rw [finsetSum_coeff]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i hi => h i hi j hj).trans_eq
    (by rw [sum_const, nsmul_eq_mul]))

lemma Early.of_mul {u : ℝ}
    (h : ∀ i j : ℕ, i + j < k → |p.coeff i * q.coeff j| ≤ u) :
    Early (p * q) k (k * u) := by
  intro j hj
  have hu : 0 ≤ u := (abs_nonneg _).trans (h j 0 (by simpa using hj))
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _i ∈ range (j+1), u := sum_le_sum fun i hi => h i (j-i) (by
      have := mem_range.mp hi
      omega)
    _ = ((j+1 : ℕ) : ℝ) * u := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hu

lemma Early.mul (hp : Early p k b) (hq : Early q k c) : Early (p * q) k (k * (b * c)) := by
  refine Early.of_mul fun i j hij => ?_
  rw [abs_mul]
  exact mul_le_mul (hp i (by omega)) (hq j (by omega)) (abs_nonneg _)
    ((abs_nonneg _).trans (hp i (by omega)))

lemma Bound.linear (hp : Bound p b) (ha : |a| ≤ M) :
    Bound ((X - C a) * p) ((1 + M) * b) := by
  intro j
  have hx : |(X * p).coeff j| ≤ b := by
    cases j with
    | zero => rw [coeff_X_mul_zero, abs_zero]; exact hp.nonneg
    | succ j => rw [coeff_X_mul]; exact hp j
  rw [sub_mul, coeff_sub, add_mul, one_mul]
  refine (abs_sub ..).trans (add_le_add hx ?_)
  rw [coeff_C_mul, abs_mul]
  exact mul_le_mul ha (hp j) (abs_nonneg _) ((abs_nonneg _).trans ha)

lemma Bound.linear_pow (hp : Bound p b) (ha : |a| ≤ M) (k : ℕ) :
    Bound ((X - C a) ^ k * p) ((1 + M) ^ k * b) := by
  induction k with
  | zero => simpa only [pow_zero, one_mul] using hp
  | succ k ih =>
    simpa only [pow_succ', mul_assoc] using ih.linear ha

lemma Bound.product (hp : Bound p b) {s : Finset ι} {e : ι → ℝ}
    (he : ∀ i ∈ s, |e i| ≤ M) (k : ℕ) :
    Bound ((∏ i ∈ s, (X - C (e i))) ^ k * p) ((1 + M) ^ (k * s.card) * b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hp
  | @insert i s hi ih =>
    rw [prod_insert hi, mul_pow, mul_assoc, card_insert_of_notMem hi,
      Nat.mul_add, Nat.mul_one, add_comm (k * s.card), pow_add, mul_assoc]
    exact (ih fun j hj => he j (mem_insert_of_mem hj)).linear_pow (he i (mem_insert_self ..)) k

lemma Bound.shift (hp : Bound p b) (ha : |a| ≤ M) (hk : p.natDegree < k) :
    Bound (taylor (-a) p) (k * ((1 + M) ^ k * b)) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans ha
  rw [p.as_sum_range_C_mul_X_pow' hk, map_sum]
  nth_rw 2 [← card_range k]
  apply Bound.sum
  intro i hi
  rw [taylor_mul, taylor_pow, taylor_X, taylor_C, map_neg, ← sub_eq_add_neg, mul_comm]
  refine ((Bound.constant (hp i)).linear_pow ha i).mono ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith : 1 ≤ 1 + M)
    (mem_range.mp hi).le) hp.nonneg

lemma Bound.product_shift (hp : Bound p b) {s : Finset ι} {e : ι → ℝ}
    (he : ∀ i ∈ s, |e i| ≤ M) (ha : |a| ≤ M) (k : ℕ) :
    Bound (taylor a ((∏ i ∈ s, (X - C (e i))) ^ k) * p) ((1 + 2*M) ^ (k * s.card) * b) := by
  have hh (i : ι) : taylorAlgHom a (X - C (e i)) = X - C (e i - a) := by
    rw [taylorAlgHom_apply, map_sub, map_sub, taylor_X, taylor_C]
    abel
  rw [← taylorAlgHom_apply, map_pow, map_prod]
  simp_rw [hh]
  apply hp.product
  intro i hi
  exact (abs_sub ..).trans ((add_le_add (he i hi) ha).trans_eq (two_mul _).symm)

lemma Early.prod {s : Finset ι} {f : ι → ℝ[X]}
    (h : ∀ i ∈ s, Early (f i) k b) : Early (∏ i ∈ s, f i) k ((k * b) ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Bound.one.early k
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, pow_succ', mul_assoc]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

/-- In a low-degree coefficient of a product, some factor must be used
at an order strictly below its assigned cutoff. -/
lemma Early.prod_low {s : Finset ι} {f : ι → ℝ[X]} {r : ι → ℕ} {t : ℝ}
    (hb : 0 ≤ b) (ht : 0 ≤ t)
    (h : ∀ i ∈ s, Early (f i) k b) (hl : ∀ i ∈ s, Early (f i) (r i) (b*t)) :
    Early (∏ i ∈ s, f i) (min k (∑ i ∈ s, r i)) ((k * b) ^ s.card * t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Early]
  | @insert i s hi ih =>
    have hg : ∀ j ∈ s, Early (f j) k b := fun j hj => h j (mem_insert_of_mem hj)
    have hh := ih hg fun j hj => hl j (mem_insert_of_mem hj)
    have hg' := Early.prod hg
    rw [prod_insert hi, sum_insert hi, card_insert_of_notMem hi, pow_succ']
    refine (Early.of_mul (u := b * ((k * b) ^ s.card * t)) (p := f i)
      (q := ∏ j ∈ s, f j) (k := min k (r i + ∑ j ∈ s, r j)) ?_).mono ?_
    · intro a d had
      rw [abs_mul]
      by_cases ha : a < r i
      · refine (mul_le_mul (hl i (mem_insert_self ..) a ha)
          (hg' d (by omega)) (abs_nonneg _) (mul_nonneg hb ht)).trans_eq ?_
        ring
      · exact mul_le_mul (h i (mem_insert_self ..) a (by omega)) (hh d (by omega))
          (abs_nonneg _) hb
    · refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr
        (min_le_left _ _)) (by positivity)).trans_eq ?_
      ring

end Mbl.Jacobi.Hermite
