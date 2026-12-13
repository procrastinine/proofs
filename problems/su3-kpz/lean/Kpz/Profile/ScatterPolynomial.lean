import Kpz.Profile.ScatterFactors

/-!
# The matrix polynomial attached to an ordered list

The product of `m` factors is monic of degree `m`. Its next coefficient
determines the first plane once the corresponding coefficient of the
remaining suffix is known. The same degree bound applies to the reverse
product of the complementary factors.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Polynomial
open scoped ComplexConjugate

namespace Kpz.Profile.Scatter

variable {α d e f : Type} [Fintype d] [DecidableEq d]

/-- Evaluate a polynomial matrix entry by entry. -/
def atZ (z : ℂ) (M : Matrix d e ℂ[X]) : Matrix d e ℂ := M.map (evalRingHom z)

lemma atZ_apply (z : ℂ) (M : Matrix d e ℂ[X]) (i : d) (j : e) :
    atZ z M i j = (M i j).eval z := rfl

lemma atZ_mul (z : ℂ) (M : Matrix e d ℂ[X]) (N : Matrix d f ℂ[X]) :
    atZ z (M * N) = atZ z M * atZ z N := Matrix.map_mul

lemma atZ_add (z : ℂ) (M N : Matrix e f ℂ[X]) :
    atZ z (M + N) = atZ z M + atZ z N := Matrix.map_add _ (map_add _) _ _

lemma atZ_sub (z : ℂ) (M N : Matrix e f ℂ[X]) :
    atZ z (M - N) = atZ z M - atZ z N := Matrix.map_sub _ (map_sub _) _ _

lemma atZ_one (z : ℂ) : atZ z (1 : Matrix d d ℂ[X]) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

lemma atZ_smul (z : ℂ) (p : ℂ[X]) (M : Matrix e f ℂ[X]) :
    atZ z (p • M) = p.eval z • atZ z M :=
  Matrix.map_smulₛₗ _ (eval z) p (fun _ => eval_mul) M

/-- A common bound for the degrees of all entries. -/
def DegreeLE (n : ℕ) (M : Matrix e f ℂ[X]) : Prop := ∀ i j, (M i j).natDegree ≤ n

namespace DegreeLE

variable {m n : ℕ}

lemma mono {M : Matrix e f ℂ[X]} (h : DegreeLE m M) (hm : m ≤ n) : DegreeLE n M :=
  fun i j => (h i j).trans hm

lemma mul {M : Matrix e d ℂ[X]} {N : Matrix d f ℂ[X]} (hm : DegreeLE m M) (hn : DegreeLE n N) :
    DegreeLE (m + n) (M * N) := by
  intro i j
  rw [Matrix.mul_apply]
  exact natDegree_sum_le_of_forall_le _ _ fun k _ =>
    natDegree_mul_le.trans (Nat.add_le_add (hm i k) (hn k j))

lemma add {M N : Matrix e f ℂ[X]} (hm : DegreeLE n M) (hn : DegreeLE n N) :
    DegreeLE n (M + N) :=
  fun i j => (natDegree_add_le _ _).trans (max_le (hm i j) (hn i j))

lemma sub {M N : Matrix e f ℂ[X]} (hm : DegreeLE n M) (hn : DegreeLE n N) :
    DegreeLE n (M - N) :=
  fun i j => (natDegree_sub_le _ _).trans (max_le (hm i j) (hn i j))

lemma const (M : Matrix e f ℂ) : DegreeLE 0 (M.map C) := by
  intro i j
  simp

lemma one : DegreeLE 0 (1 : Matrix d d ℂ[X]) := by
  intro i j
  simp [Matrix.one_apply]
  split <;> simp

lemma leading (n : ℕ) : DegreeLE n ((X : ℂ[X]) ^ n • (1 : Matrix d d ℂ[X])) := by
  intro i j
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split <;> simp

end DegreeLE

/-- Coefficient of a matrix polynomial. -/
def coefficient (n : ℕ) (M : Matrix e f ℂ[X]) : Matrix e f ℂ :=
  M.map fun p => p.coeff n

lemma coefficient_apply (n : ℕ) (M : Matrix e f ℂ[X]) (i : e) (j : f) :
    coefficient n M i j = (M i j).coeff n := rfl

lemma coefficient_sub (n : ℕ) (M N : Matrix e f ℂ[X]) :
    coefficient n (M - N) = coefficient n M - coefficient n N := by
  ext i j
  simp [coefficient]

lemma coefficient_leading (n : ℕ) :
    coefficient n ((X : ℂ[X]) ^ n • (1 : Matrix d d ℂ[X])) = 1 := by
  ext i j
  simp only [coefficient_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split <;> simp

lemma degree_lower {n : ℕ} {M : Matrix e f ℂ[X]} (hm : DegreeLE n M)
    (hzero : coefficient n M = 0) : DegreeLE (n - 1) M := by
  intro i j
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro N hN
  rcases (show n ≤ N by omega).eq_or_lt with h | h
  · subst N
    exact congrArg (fun A => A i j) hzero
  · exact coeff_eq_zero_of_natDegree_lt ((hm i j).trans_lt h)

/-- A single linear polynomial with prescribed constant matrix. -/
def linear (A : Matrix d d ℂ) : Matrix d d ℂ[X] := (X : ℂ[X]) • 1 + A.map C

lemma atZ_linear (z : ℂ) (A : Matrix d d ℂ) :
    atZ z (linear A) = z • (1 : Matrix d d ℂ) + A := by
  rw [linear, atZ_add, atZ_smul, eval_X, atZ_one]
  congr 1
  ext i j
  simp [atZ_apply]

lemma degree_linear (A : Matrix d d ℂ) : DegreeLE 1 (linear A) := by
  have h : DegreeLE 1 ((X : ℂ[X]) • (1 : Matrix d d ℂ[X])) := by
    simpa only [pow_one] using (DegreeLE.leading (d := d) 1)
  exact h.add ((DegreeLE.const A).mono (by decide))

lemma coefficient_mul_linear (A : Matrix d d ℂ) (M : Matrix d d ℂ[X]) (n : ℕ) :
    coefficient (n + 1) (linear A * M) =
      coefficient n M + A * coefficient (n + 1) M := by
  rw [linear, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
  ext i j
  simp only [coefficient_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, coeff_add,
    coeff_X_mul, Matrix.mul_apply, finsetSum_coeff, Matrix.map_apply, coeff_C_mul]

lemma coefficient_mul_linear_zero (A : Matrix d d ℂ) (M : Matrix d d ℂ[X]) :
    coefficient 0 (linear A * M) = A * coefficient 0 M := by
  rw [linear, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
  ext i j
  simp only [coefficient_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, coeff_add,
    coeff_X_mul_zero, zero_add, Matrix.mul_apply, finsetSum_coeff, Matrix.map_apply, coeff_C_mul]

variable (s : α → RowLabel) (P : α → Plane d)

/-- Polynomial product in the order of the list. -/
def polyProduct (L : List α) : Matrix d d ℂ[X] :=
  (L.map fun i => linear ((s i).factor (P i).val 0)).prod

lemma polyProduct_cons (i : α) (L : List α) :
    polyProduct s P (i :: L) = linear ((s i).factor (P i).val 0) * polyProduct s P L := rfl

lemma atZ_product (L : List α) (z : ℂ) :
    atZ z (polyProduct s P L) = product s L P z := by
  induction L with
  | nil => exact atZ_one z
  | cons i L ih =>
    rw [polyProduct_cons, atZ_mul, atZ_linear, ih, product_cons, RowLabel.factor_linear _ _ z]

lemma degree_product (L : List α) : DegreeLE L.length (polyProduct s P L) := by
  induction L with
  | nil => exact DegreeLE.one
  | cons i L ih =>
    rw [List.length_cons, Nat.add_comm, polyProduct_cons]
    exact (degree_linear _).mul ih

lemma monic_product (L : List α) : coefficient L.length (polyProduct s P L) = 1 := by
  induction L with
  | nil =>
    change coefficient 0 (1 : Matrix d d ℂ[X]) = 1
    ext i j
    simp only [coefficient_apply, Matrix.one_apply]
    split <;> simp
  | cons i L ih =>
    have he : coefficient (L.length + 1) (polyProduct s P L) = 0 := by
      ext x y
      exact coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (degree_product s P L x y))
    rw [List.length_cons, polyProduct_cons, coefficient_mul_linear, he, ih, Matrix.mul_zero, add_zero]

lemma degree_remainder (L : List α) :
    DegreeLE (L.length - 1) (polyProduct s P L - (X : ℂ[X]) ^ L.length • 1) := by
  apply degree_lower ((degree_product s P L).sub (DegreeLE.leading _))
  rw [coefficient_sub, monic_product, coefficient_leading, sub_self]

/-- Coefficient immediately below the leading one, zero for the empty list. -/
def nextCoeff : List α → Matrix d d ℂ
  | [] => 0
  | i :: L => coefficient L.length (polyProduct s P (i :: L))

lemma nextCoeff_cons (i : α) (L : List α) :
    nextCoeff s P (i :: L) = (s i).factor (P i).val 0 + nextCoeff s P L := by
  rw [nextCoeff, polyProduct_cons]
  cases L with
  | nil =>
    have h : coefficient 0 (polyProduct s P []) = 1 := monic_product s P []
    rw [List.length_nil, coefficient_mul_linear_zero, h, Matrix.mul_one, nextCoeff, add_zero]
  | cons j L =>
    rw [List.length_cons, coefficient_mul_linear, ← List.length_cons (a := j), monic_product,
      Matrix.mul_one, add_comm]
    rfl

end Kpz.Profile.Scatter
