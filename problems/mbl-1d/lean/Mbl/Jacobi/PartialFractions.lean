module

public import Mbl.Jacobi.Poles
public import Mbl.Jacobi.PoleExpansion

/-!
# Partial fractions and the regular moment test

The residue functional is applied to products of resolvent factors.
Separating two distinct poles lowers the order by one. This gives
the regular Taylor coefficients used in the polynomial test.
-/

@[expose] public section
noncomputable section

open Finset

namespace Mbl.Jacobi.Poles

variable {I R : Type*} [CommRing R] [Algebra ℝ R] {e d : I → ℝ}
    (P : Poles e d R)

local notation "ι" => algebraMap ℝ R

private lemma first (i j : I) (h : e i ≠ e j) (k : ℕ) :
    P.L (P.g i ^ (k+1) * P.g j) =
      -(d j - d i) * ((-(e i - e j)⁻¹) ^ k * (e i - e j)⁻¹) := by
  have ha := sub_ne_zero.mpr h
  induction k with
  | zero =>
    have hh := P.split_with i j 1
    rw [one_mul, one_mul, P.simple, P.simple] at hh
    apply mul_left_cancel₀ ha
    rw [pow_one, hh, pow_zero]
    field_simp
    ring
  | succ k ih =>
    have hh := P.split_with i j (P.g i ^ (k+1))
    rw [← pow_succ, P.higher, ih] at hh
    apply mul_left_cancel₀ ha
    rw [hh, pow_succ]
    field_simp
    ring

private lemma second (i j : I) (h : e i ≠ e j) (k : ℕ) :
    P.L (P.g i ^ (k+1) * P.g j ^ 2) =
      -(d j - d i) * (((k+1) * (e i - e j)⁻¹) * ((-(e i - e j)⁻¹) ^ k * (e i - e j)⁻¹)) := by
  have ha := sub_ne_zero.mpr h
  induction k with
  | zero =>
    have hh := P.split_with i j (P.g j)
    rw [mul_comm (P.g j) (P.g i), mul_assoc (P.g i), ← sq,
      show P.g i = P.g i ^ (0+1) by rw [pow_one], P.first i j h 0, P.higher j 0] at hh
    apply mul_left_cancel₀ ha
    rw [hh]
    simp only [Nat.cast_zero, pow_zero]
    field_simp
    ring
  | succ k ih =>
    have hh := P.split_with i j (P.g i ^ (k+1) * P.g j)
    rw [mul_right_comm _ (P.g j) (P.g i), ← pow_succ, mul_assoc (P.g i ^ (k+1+1)), ← sq,
      mul_assoc (P.g i ^ (k+1)), ← sq, P.first i j h (k+1), ih] at hh
    apply mul_left_cancel₀ ha
    rw [hh, pow_succ, Nat.cast_succ]
    field_simp
    ring

lemma principal (i j : I) (he : Function.Injective e) (k : ℕ) (a b : ℝ) :
    P.L (P.g i ^ (k+1) * (ι a * P.g j ^ 2 + ι b * P.g j)) =
      -((d j - d i) * Hermite.kernel (e i - e j) a b k) := by
  rw [mul_add, map_add, mul_left_comm _ (ι a), mul_left_comm _ (ι b), P.scalar, P.scalar]
  by_cases hij : i = j
  · subst j
    rw [← pow_add, ← pow_succ, P.higher, P.higher, sub_self]
    ring
  · rw [P.first i j (he.ne hij), P.second i j (he.ne hij), Hermite.kernel]
    ring

variable [Fintype I]

/-- A spectral sum of simple poles. -/
def transform (f : I → ℝ) : R := ∑ i, ι (f i) * P.g i

/-- The simple-pole coefficients of the square of a spectral sum. -/
def slopes (e f : I → ℝ) (i : I) : ℝ := 2 * ∑ j, f i * f j / (e i - e j)

omit [Fintype I] in
private lemma cross [DecidableEq I] (he : Function.Injective e) (f : I → ℝ) (i j : I) :
    (ι (f i) * P.g i) * (ι (f j) * P.g j) =
      (if i = j then ι (f i ^ 2) * P.g i ^ 2 else 0) +
        (ι (f i * f j / (e i - e j)) * P.g i + ι (f j * f i / (e j - e i)) * P.g j) := by
  by_cases h : i = j
  · subst j
    simp only [ite_true, sub_self, div_zero, map_zero, zero_mul, add_zero, map_pow]
    ring
  · have hz := sub_ne_zero.mpr (he.ne h)
    rw [ite_eq_right h, zero_add, ← neg_sub (e i) (e j), div_neg_eq_neg_div, mul_comm (f j),
      map_neg, neg_mul, ← sub_eq_add_neg, ← mul_sub, ← P.split, ← mul_assoc _ (ι (e i - e j)), ← map_mul,
      div_mul_cancel₀ _ hz, map_mul]
    ring

theorem square (he : Function.Injective e) (f : I → ℝ) :
    P.transform f ^ 2 =
      ∑ i, (ι (f i ^ 2) * P.g i ^ 2 + ι (slopes e f i) * P.g i) := by
  classical
  let b (i j : I) := ι (f i * f j / (e i - e j)) * P.g i
  have hdiag (i : I) :
      ∑ j, (ι (f i) * P.g i) * (ι (f j) * P.g j) =
        ι (f i ^ 2) * P.g i ^ 2 + ((∑ j, b i j) + ∑ j, b j i) := by
    simp only [P.cross he, sum_add_distrib, b, sum_ite_eq, mem_univ, ite_true]
  have hs (i : I) : ι (slopes e f i) * P.g i = (∑ j, b i j) + ∑ j, b i j := by
    rw [slopes, two_mul, map_add, add_mul, map_sum, Finset.sum_mul]
  rw [transform, sq, sum_mul]
  simp_rw [mul_sum, hdiag, hs, sum_add_distrib]
  rw [sum_comm (f := fun i j => b j i)]

theorem moment_eq (he : Function.Injective e) (f : I → ℝ) (i : I) (k : ℕ) :
    P.L (P.g i ^ (k+1) * P.transform f ^ 2) =
      -Hermite.moment e d (fun j => f j ^ 2) (slopes e f) i k := by
  rw [P.square he, mul_sum, map_sum, Hermite.moment, ← sum_neg_distrib]
  exact sum_congr rfl fun j _ => P.principal i j he k _ _

end Mbl.Jacobi.Poles
