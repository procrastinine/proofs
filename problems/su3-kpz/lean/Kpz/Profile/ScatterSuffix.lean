import Kpz.Profile.ScatterDual

/-!
# Linear determination of an entire suffix

Let `T = A S` with a suffix of length `b`. A monic polynomial matrix of
degree `b` is forced to equal `S` if it annihilates `T♯` at the two
roots of each suffix label. For a homogeneous solution `D`, first
cancel `A♯` at the nodes. Every entry of `D S♯` has degree strictly
less than the number of distinct nodes, so polynomial interpolation
finishes the argument. This proof also applies to a single unknown row.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Polynomial
open scoped ComplexConjugate

namespace Kpz.Profile.Scatter

variable {α d e : Type} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
  (s : α → RowLabel) {I A L : List α} {P Q : α → Plane d}

private lemma cancel_right_zero {M : Matrix e d ℂ} {Z : Matrix d d ℂ} (hZ : IsUnit Z)
    (he : M * Z = 0) : M = 0 := by
  obtain ⟨R, hR⟩ := hZ.exists_right_inv
  calc
    M = M * (Z * R) := by rw [hR, Matrix.mul_one]
    _ = 0 := by rw [← Matrix.mul_assoc, he, Matrix.zero_mul]

private lemma zero_at_nodes {M : Matrix e d ℂ[X]} (hs : Separated s L)
    (hl : 0 < L.length) (hm : DegreeLE (L.length - 1 + L.length) M)
    (he : ∀ z ∈ nodes s L, atZ z M = 0) : M = 0 := by
  classical
  refine Matrix.ext fun i j => ?_
  rw [Matrix.zero_apply]
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (M i j) (nodes s L).toFinset
  · intro z hz
    exact congrArg (fun N => N i j) (he z (List.mem_toFinset.mp hz))
  · rw [List.toFinset_card_of_nodup (nodes_nodup s hs), nodes_length]
    exact (hm i j).trans_lt (by omega)

private lemma cancel_dual_poly {D : Matrix e d ℂ[X]}
    (h : D * dualPoly s Q L = 0) : D = 0 := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.zero_apply]
  apply Polynomial.eq_of_infinite_eval_eq
  refine ((List.finite_toSet (nodes s L)).infinite_compl).mono ?_
  intro z hz
  have hu := isUnit_dual s Q (L := L) (z := z) hz
  have he : atZ z D = 0 := by
    apply cancel_right_zero hu
    rw [← atZ_dual, ← atZ_mul, h]
    ext x y
    simp [atZ_apply]
  change (D i j).eval z = eval z (0 : ℂ[X])
  rw [eval_zero]
  exact congrArg (fun M => M i j) he

/-- Homogeneous interpolation has trivial kernel. The number of rows of
`D` is arbitrary, so one can solve for each row independently. -/
theorem suffix_kernel (hs : Separated s (A ++ L)) (hl : 0 < L.length)
    (ht : ∀ z, product s I P z = product s (A ++ L) Q z)
    (D : Matrix e d ℂ[X]) (hd : DegreeLE (L.length - 1) D)
    (he : ∀ z ∈ nodes s L, atZ z D * dual s P I z = 0) : D = 0 := by
  apply cancel_dual_poly (Q := Q) (L := L) s
  apply zero_at_nodes s (List.pairwise_append.mp hs).2.1 hl (hd.mul (degree_dual s Q L))
  intro z hz
  have hdual : dual s P I z = dual s Q L z * dual s Q A z := by
    rw [← dual_append, dual, dual, ht]
  have hunit := isUnit_dual s Q (nodes_disjoint s hs hz)
  rw [atZ_mul, atZ_dual]
  apply cancel_right_zero hunit
  rw [Matrix.mul_assoc, ← hdual, he z hz]

/-- The actual suffix annihilates the known complementary product of
the input at all its own nodes. -/
lemma suffix_equations (ht : ∀ z, product s I P z = product s (A ++ L) Q z) :
    ∀ z ∈ nodes s L, atZ z (polyProduct s Q L) * dual s P I z = 0 := by
  intro z hz
  have hdual : dual s P I z = dual s Q L z * dual s Q A z := by
    rw [← dual_append, dual, dual, ht]
  rw [atZ_product, hdual, ← Matrix.mul_assoc, product_dual, (denominator_eq_zero s).mpr hz,
    zero_smul, Matrix.zero_mul]

/-- The annihilation equations characterize every suffix, including the
empty suffix. This version uses no meromorphic functions or residues. -/
theorem suffix_unique (hs : Separated s (A ++ L))
    (ht : ∀ z, product s I P z = product s (A ++ L) Q z)
    (S : Matrix d d ℂ[X]) (hd : DegreeLE L.length S)
    (hm : coefficient L.length S = 1)
    (he : ∀ z ∈ nodes s L, atZ z S * dual s P I z = 0) :
    S = polyProduct s Q L := by
  let D := S - polyProduct s Q L
  have hdeg : DegreeLE L.length D := hd.sub (degree_product s Q L)
  have hzero : coefficient L.length D = 0 := by
    rw [show D = S - polyProduct s Q L from rfl, coefficient_sub, hm, monic_product, sub_self]
  apply sub_eq_zero.mp
  change D = 0
  rcases Nat.eq_zero_or_pos L.length with hl | hl
  · ext i j n
    cases n with
    | zero =>
      rw [hl] at hzero
      rw [Matrix.zero_apply, coeff_zero]
      exact congrArg (fun M => M i j) hzero
    | succ n =>
      rw [Matrix.zero_apply, coeff_zero, coeff_eq_zero_of_natDegree_lt ((hdeg i j).trans_lt (by omega))]
  · apply suffix_kernel s hs hl ht D (degree_lower hdeg hzero)
    intro z hz
    rw [show D = S - polyProduct s Q L from rfl, atZ_sub, Matrix.sub_mul, he z hz,
      suffix_equations s ht z hz, sub_self]

end Kpz.Profile.Scatter
