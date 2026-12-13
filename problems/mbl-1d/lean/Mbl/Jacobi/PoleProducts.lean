module

public import Mbl.Jacobi.PoleGap

/-!
# Uniform residue bounds for products of transforms

Separating unequal poles reduces the number of factors. The resulting
estimate for arbitrary products depends on inverse level distances only
through powers controlled by the order of the product.
-/

@[expose] public section
noncomputable section

open Finset

namespace Mbl.Jacobi.Poles

variable {I R : Type*} [CommRing R] [Algebra ℝ R] {e d : I → ℝ}
    (P : Poles e d R) {H D a b : ℝ} {X : R}

local notation "ι" => algebraMap ℝ R

private lemma constant_poles (i : I) (l : List I) (h : ∀ j ∈ l, j = i) :
    (l.map P.g).prod = P.g i ^ l.length := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ',
      h j (List.mem_cons_self ..), ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

lemma pole_product (h : PoleGap e H) (hd : ∀ i, |d i| ≤ D) (l : List I) (i : I) :
    |P.L (P.g i * (l.map P.g).prod)| ≤ (2*H)^l.length * D := by
  classical
  have hH := h.nonneg
  have hD := (abs_nonneg _).trans (hd i)
  by_cases hc : ∀ j ∈ l, j = i
  · rw [P.constant_poles i l hc, ← pow_succ']
    cases l.length with
    | zero => simpa [P.simple] using hd i
    | succ k =>
      rw [P.higher, abs_zero]
      positivity
  · push Not at hc
    obtain ⟨j, hj, hji⟩ := hc
    have he : l.length = (l.erase j).length + 1 := by
      rw [List.length_erase_of_mem hj]
      have := List.length_pos_of_mem hj
      omega
    have hi' := pole_product h hd (l.erase j) i
    have hj' := pole_product h hd (l.erase j) j
    rw [← List.prod_map_erase P.g hj, he, pow_succ', mul_assoc (2*H)]
    rw [show P.g i * (P.g j * ((l.erase j).map P.g).prod) =
        ((l.erase j).map P.g).prod * P.g i * P.g j by ring]
    refine (h.remove hji.symm ?_).trans_eq (show H *
      ((2*H)^(l.erase j).length * D + (2*H)^(l.erase j).length * D) = _ by ring)
    rw [P.split_with, mul_comm _ (P.g i), mul_comm _ (P.g j)]
    exact (abs_sub ..).trans (add_le_add hi' hj')
termination_by l.length
decreasing_by all_goals omega

/-- A residue estimate stable under multiplication by simple poles. -/
def ProductBound (H b : ℝ) (X : R) : Prop :=
  ∀ l : List I, |P.L (X * (l.map P.g).prod)| ≤ (2*H)^l.length * b

variable {P}

lemma ProductBound.base (h : P.ProductBound H b X) : |P.L X| ≤ b := by
  simpa using h []

variable [Fintype I] {f : I → ℝ}

lemma transform_bound (P : Poles e d R) (h : PoleGap e H) (hd : ∀ i, |d i| ≤ D)
    (hf : ∀ i, |f i| ≤ a) : P.ProductBound H (Fintype.card I * a * D) (P.transform f) := by
  intro l
  rw [transform, sum_mul, map_sum]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _i : I, a * ((2*H)^l.length * D) := by
      refine sum_le_sum fun i _ => ?_
      rw [mul_assoc, P.scalar, abs_mul]
      exact mul_le_mul (hf i) (P.pole_product h hd l i) (abs_nonneg _) ((abs_nonneg _).trans (hf i))
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

lemma ProductBound.mul (hx : P.ProductBound H b X) (hf : ∀ i, |f i| ≤ a) :
    P.ProductBound H ((2*H*Fintype.card I*a)*b) (X * P.transform f) := by
  intro l
  rw [transform, mul_sum, sum_mul, map_sum]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _i : I, a * ((2*H)^(l.length+1) * b) := by
      refine sum_le_sum fun i _ => ?_
      have hh := hx (i :: l)
      rw [List.map_cons, List.prod_cons, List.length_cons] at hh
      rw [mul_left_comm X, mul_assoc (ι _), mul_assoc X, P.scalar, abs_mul]
      exact mul_le_mul (hf i) hh (abs_nonneg _) ((abs_nonneg _).trans (hf i))
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, pow_succ]; ring

lemma ProductBound.pow (hx : P.ProductBound H b X) (hf : ∀ i, |f i| ≤ a) (k : ℕ) :
    P.ProductBound H ((2*H*Fintype.card I*a)^k*b) (X * P.transform f ^ k) := by
  induction k with
  | zero => simpa only [pow_zero, one_mul, mul_one] using hx
  | succ k ih =>
    rw [pow_succ (P.transform f), ← mul_assoc X, pow_succ', mul_assoc]
    exact ih.mul hf

end Mbl.Jacobi.Poles
