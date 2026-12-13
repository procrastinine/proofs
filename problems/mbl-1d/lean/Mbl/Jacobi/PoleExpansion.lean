module

public import Mbl.Jacobi.Hermite
public import Mathlib.Tactic.FieldSimp

/-!
# Local expansions of a sum of double and simple poles

Clearing the common denominator gives a polynomial. At each node the
two lowest Taylor coefficients depend only on its own principal part.
If its weight vanishes, the higher coefficients are controlled by the
regular part, computed directly by polynomial division.
-/

@[expose] public section
noncomputable section

open Finset Polynomial

namespace Mbl.Jacobi.Hermite

/-- Coefficient of degree j in the expansion at zero of
A / (X + δ)² + B / (X + δ), for nonzero δ. -/
def kernel (δ A B : ℝ) (j : ℕ) : ℝ :=
  ((j + 1) * A * δ⁻¹ + B) * ((-δ⁻¹)^j * δ⁻¹)

def trunc (f : ℕ → ℝ) (k : ℕ) : ℝ[X] := ∑ j ∈ range k, monomial j (f j)

lemma trunc_coeff (f : ℕ → ℝ) {j k : ℕ} (hj : j < k) : (trunc f k).coeff j = f j := by
  rw [trunc, finsetSum_coeff, sum_eq_single_of_mem j (mem_range.mpr hj)
    (fun _ _ h => coeff_monomial_of_ne _ h.symm), coeff_monomial_same]

set_option maxHeartbeats 400000 in
lemma kernel_remainder {δ : ℝ} (hδ : δ ≠ 0) (A B : ℝ) (k : ℕ) :
    X ^ k ∣ (C A + C B * (X + C δ)) - (X + C δ)^2 * trunc (kernel δ A B) k := by
  rw [X_pow_dvd_iff]
  intro j hj
  rw [coeff_sub, coeff_add, coeff_C_mul, coeff_add, sq, mul_assoc, add_mul, coeff_add,
    coeff_C_mul, add_mul, coeff_add, coeff_C_mul]
  cases j with
  | zero =>
    simp only [coeff_C_zero, coeff_X_zero, coeff_X_mul_zero, trunc_coeff _ hj, kernel,
      Nat.cast_zero, pow_zero]
    field_simp
    ring
  | succ j =>
    rw [coeff_X_mul, coeff_add, coeff_C_mul, coeff_X_mul, coeff_C_of_ne_zero (Nat.succ_ne_zero j),
      coeff_C_of_ne_zero (Nat.succ_ne_zero j), trunc_coeff _ hj, trunc_coeff _ (by omega : j < k)]
    cases j with
    | zero =>
      rw [coeff_X_mul_zero, coeff_X_one]
      simp only [kernel, Nat.cast_zero, Nat.cast_succ, pow_zero, pow_succ]
      field_simp
      ring
    | succ j =>
      rw [coeff_X_mul, trunc_coeff _ (by omega : j < k), coeff_X,
        ite_eq_right (by omega : 1 ≠ j+1+1)]
      simp only [kernel, pow_succ, Nat.cast_succ]
      field_simp
      ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → ℝ}

/-- Contribution of one pole after multiplying by the square of the
common denominator. -/
def term (e d A B : ι → ℝ) (a : ℝ) (i : ι) : ℝ[X] :=
  punctured e i ^ 2 * (C (d i - a) * (C (A i) + C (B i) * (X - C (e i))))

def numerator (e d A B : ι → ℝ) (a : ℝ) : ℝ[X] := ∑ i, term e d A B a i

/-- Regular Taylor coefficient after subtracting the local weight. -/
def moment (e d A B : ι → ℝ) (i : ι) (j : ℕ) : ℝ :=
  ∑ l, (d l - d i) * kernel (e i - e l) (A l) (B l) j

lemma numerator_low (e d A B : ι → ℝ) (a : ℝ) (i : ι) {j : ℕ} (hj : j < 2) :
    (taylor (e i) (numerator e d A B a)).coeff j = (taylor (e i) (term e d A B a i)).coeff j := by
  rw [numerator, map_sum, finsetSum_coeff]
  refine sum_eq_single_of_mem i (mem_univ i) fun l _ hl => ?_
  have h : (X - C (e i)) ^ 2 ∣ term e d A B a l :=
    (pow_dvd_pow_of_dvd (punctured_dvd e hl.symm) _).mul_right _
  have h' := map_dvd (taylorAlgHom (e i)) h
  simp only [taylorAlgHom_apply, taylor_pow, taylor_X_sub_C] at h'
  exact (X_pow_dvd_iff.mp h') j hj

lemma numerator_eval (e d A B : ι → ℝ) (a : ℝ) (i : ι) :
    (numerator e d A B a).eval (e i) =
      (∏ j ∈ univ.erase i, (e i - e j)) ^ 2 * ((d i - a) * A i) := by
  rw [← taylor_coeff_zero, numerator_low _ _ _ _ _ _ (by decide : 0 < 2), taylor_coeff_zero,
    term, eval_mul, eval_pow, punctured_eval, eval_mul, eval_C, eval_add, eval_C, eval_mul,
    eval_sub, eval_X, eval_C, eval_C, sub_self, mul_zero, add_zero]

lemma numerator_degree [Nonempty ι] (e d A B : ι → ℝ) (a : ℝ) :
    (numerator e d A B a).natDegree < 2 * Fintype.card ι := by
  have hn := Fintype.card_pos (α := ι)
  suffices (numerator e d A B a).natDegree ≤ 2 * Fintype.card ι - 1 by omega
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans ?_
  rw [natDegree_pow, ← punctured_degree e i]
  have hb : (C (d i - a) * (C (A i) + C (B i) * (X - C (e i)))).natDegree ≤ 1 := by
    refine (natDegree_C_mul_le ..).trans ((natDegree_add_le ..).trans (max_le ?_ ?_))
    · rw [natDegree_C]; exact Nat.zero_le _
    · exact (natDegree_C_mul_le ..).trans_eq (natDegree_X_sub_C _)
  omega


private lemma two_poles (e : ι → ℝ) {i l : ι} (h : i ≠ l) :
    ∃ q : ℝ[X], taylor (e i) (punctured e l) = X * q ∧
      taylor (e i) (punctured e i) = (X + C (e i - e l)) * q := by
  let f (j : ι) := X - C (e j)
  refine ⟨taylor (e i) (∏ j ∈ (univ.erase l).erase i, f j), ?_, ?_⟩
  · rw [punctured, ← mul_prod_erase _ f (mem_erase.mpr ⟨h, mem_univ _⟩), taylor_mul]
    simp only [f, taylor_X_sub_C]
  · rw [punctured, ← mul_prod_erase _ f (mem_erase.mpr ⟨h.symm, mem_univ _⟩),
      erase_right_comm (a := i) (b := l), taylor_mul, map_sub]
    congr 1
    rw [map_sub, taylor_X, taylor_C, add_sub_assoc]

private lemma term_remainder (he : Function.Injective e) (d A B : ι → ℝ) (i l : ι) (k : ℕ) :
    X ^ (k+2) ∣ taylor (e i) (term e d A B (d i) l) -
      (X ^ 2 * taylor (e i) (punctured e i) ^ 2) *
        (C (d l - d i) * trunc (kernel (e i - e l) (A l) (B l)) k) := by
  by_cases hil : i = l
  · subst l
    simp [term]
  obtain ⟨q, hq, hi⟩ := two_poles e hil
  have ht := kernel_remainder (sub_ne_zero.mpr (he.ne hil)) (A l) (B l) k
  have hd := (mul_dvd_mul ht (dvd_refl (X ^ 2))).mul_right (q ^ 2 * C (d l - d i))
  have hl : taylor (e i) (X - C (e l)) = X + C (e i - e l) := by
    rw [map_sub, map_sub, taylor_X, taylor_C, add_sub_assoc]
  rw [term, taylor_mul, taylor_pow, hq, hi, taylor_mul, taylor_C, map_add, taylor_C,
    taylor_mul, taylor_C, hl, pow_add]
  exact hd.trans (dvd_of_eq (by ring))

/-- All higher coefficients at a node are determined by the regular
Taylor coefficients of the weighted rational sum there. -/
theorem numerator_remainder (he : Function.Injective e) (d A B : ι → ℝ) (i : ι) (k : ℕ) :
    X ^ (k+2) ∣ taylor (e i) (numerator e d A B (d i)) -
      (X ^ 2 * taylor (e i) (punctured e i) ^ 2) *
        (∑ l, C (d l - d i) * trunc (kernel (e i - e l) (A l) (B l)) k) := by
  rw [numerator, map_sum, Finset.mul_sum, ← sum_sub_distrib]
  exact dvd_sum fun l _ => term_remainder he d A B i l k

lemma moments_bound {M L : ℝ} (h : Separated e M L) {d A B : ι → ℝ} {i : ι} {k : ℕ} {b : ℝ}
    (hm : ∀ j < k, |moment e d A B i j| ≤ b) :
    Early (taylor (e i) (numerator e d A B (d i))) (k+2)
      (k * ((1 + 2*M) ^ (2*Fintype.card ι) * b)) := by
  let p := ∑ l, C (d l - d i) * trunc (kernel (e i - e l) (A l) (B l)) k
  have hp : Early p k b := by
    intro j hj
    unfold p
    rw [finsetSum_coeff]
    simp only [coeff_C_mul, trunc_coeff _ hj]
    exact hm j hj
  have hM := h.radius
  have hq : Bound (taylor (e i) (punctured e i) ^ 2) ((1 + 2*M) ^ (2*Fintype.card ι)) := by
    have hh := Bound.one.product_shift (s := univ.erase i) (fun j _ => h.inside j) (h.inside i) 2
    rw [mul_one, mul_one, taylor_pow] at hh
    exact hh.mono (pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left _ (card_le_univ _)))
  have hprod := (hq.early k).mul hp
  intro j hj
  have hh := (X_pow_dvd_iff.mp (numerator_remainder h.injective d A B i k)) j hj
  rw [coeff_sub, mul_assoc, coeff_X_pow_mul'] at hh
  rw [sub_eq_zero.mp hh]
  split
  · exact hprod (j-2) (by omega)
  · rw [abs_zero]
    by_cases hk : k = 0
    · simp only [hk, Nat.cast_zero, zero_mul, le_refl]
    · exact (abs_nonneg _).trans (hprod 0 (Nat.pos_of_ne_zero hk))

end Mbl.Jacobi.Hermite
