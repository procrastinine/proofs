module

public import Mbl.Jacobi.Response

/-!
# Entries of the two response matrices at a cut

To recover the first row one needs only two exterior half-rows,
the diagonal between the two sites, and the edges between them.
A discrete Green identity relates each of these entries to the matrix
of direct responses, with a single correction on each interior edge.
-/

@[expose] public section
noncomputable section

namespace Mbl.Jacobi.Green

variable {n : ℕ} {A : Chain n} {R : Type*} [CommRing R] [Algebra ℝ R]
    (P : Green A R) (L : R →ₗ[ℝ] ℝ) {x y i j : ℕ}

local notation "ι" => algebraMap ℝ R

private lemma match_response (k : ℕ)
    (hl : P.g i x * P.g j y = P.g x y * P.g i j)
    (hr : P.g i y * P.g j x = P.g x y * P.g i j) :
    P.response L x y k i j = P.bulk L x y k i j := by
  rw [response, bulk]
  congr 1
  rw [middle, middle, ← map_add, mul_assoc, mul_assoc (P.link x y k), hl, hr, link, factor]
  congr 1
  ring

lemma left_match (hε : P.ε = 1) (k : ℕ) (hi : 1 ≤ i) (hix : i ≤ x)
    (hxy : x ≤ y) (hn : x ≤ n) :
    P.response L x y k i x = P.bulk L x y k i x := by
  refine P.match_response L k (mul_comm ..) ?_
  rw [← P.through hε hi hix hxy hn, mul_comm]

lemma right_match (hε : P.ε = 1) (k : ℕ) (hx : 1 ≤ x) (hxy : x ≤ y)
    (hyj : y ≤ j) (hn : y ≤ n) :
    P.response L x y k y j = P.bulk L x y k y j := by
  refine P.match_response L k ?_ ?_
  · rw [P.symm y x, P.symm j y]
  · rw [P.symm j x, mul_comm, ← P.through hε hx hxy hyj hn]

lemma diagonal_match (hε : P.ε = 1) (k : ℕ) (hx : 1 ≤ x) (hxi : x ≤ i)
    (hiy : i ≤ y) (hn : i ≤ n) :
    P.response L x y k i i = P.bulk L x y k i i := by
  apply P.match_response L k
  · rw [P.symm i x, P.through hε hx hxi hiy hn]
  · rw [mul_comm, P.symm i x, P.through hε hx hxi hiy hn]

lemma edge_match (hε : P.ε = 1) (k : ℕ) (hx : 1 ≤ x) (hxi : x ≤ i)
    (hiy : i < y) (hn : i ≤ n) :
    A.t i * P.response L x y k i (i+1) =
      A.t i * P.bulk L x y k i (i+1) + L (P.factor x y k) := by
  have ha := P.wronskian_across hε hx hxi hiy hn
  rw [wronskian] at ha
  have hb := P.across_edge hε hx hxi hiy hn
  rw [response, bulk, mul_add, mul_add (A.t i) (L _), add_right_comm (A.t i * L _)]
  congr 1
  rw [middle, middle, ← map_add, ← map_coeff, ← map_coeff, ← map_add, link, factor,
    P.symm i x, P.symm (i+1) x]
  congr 1
  linear_combination (P.g x y * P.g x x ^ k) * ha +
    (2 * ι (A.t i) * P.g x y * P.g x x ^ k) * hb

/-- Bounds on the scalar and its diagonal and hopping derivatives at a
fixed order of differentiation in the first site potential. -/
structure Tested (x y k : ℕ) (b : ℝ) : Prop where
  scalar : |L (P.factor x y k)| ≤ b
  diag : ∀ i, 1 ≤ i → i ≤ n → |P.response L x y k i i| ≤ b
  edge : ∀ i, 1 ≤ i → i+1 ≤ n → |A.t i * P.response L x y k i (i+1)| ≤ b

variable {P L} {k : ℕ} {b : ℝ}

lemma Tested.diagonal (h : P.Tested L x y k b) (hε : P.ε = 1) (hx : 1 ≤ x)
    (hxi : x ≤ i) (hiy : i ≤ y) (hn : y ≤ n) : |P.bulk L x y k i i| ≤ b := by
  rw [← P.diagonal_match L hε k hx hxi hiy (hiy.trans hn)]
  exact h.diag i (hx.trans hxi) (hiy.trans hn)

lemma Tested.neighbor (h : P.Tested L x y k b) (hε : P.ε = 1) (hx : 1 ≤ x)
    (hxi : x ≤ i) (hiy : i < y) (hn : y ≤ n) : |A.t i * P.bulk L x y k i (i+1)| ≤ 2*b := by
  have he := P.edge_match L hε k hx hxi hiy (hiy.le.trans hn)
  rw [eq_sub_iff_add_eq.mpr he.symm, two_mul]
  exact (abs_sub ..).trans (add_le_add (h.edge i (by omega) (by omega)) h.scalar)

end Mbl.Jacobi.Green
