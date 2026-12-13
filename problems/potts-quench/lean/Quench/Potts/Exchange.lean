module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

/-!
# Moving one angle through a Potts row

Each row has a finite set of sites with a permutation giving the successor.
The two lists of weights can be nonconstant. The proof uses an identity at one
colour, symmetry of the auxiliary matrix, and cancellation round the cycles.
-/

@[expose] public section
noncomputable section

open Finset
namespace Quench.Potts

variable {C J : Type*} [Fintype C] [DecidableEq C] [Fintype J] [DecidableEq J]

/-- The number of colours as a real coefficient. -/
def q (C : Type*) [Fintype C] : ℝ := Fintype.card C

def δ (a b : C) : ℝ := if a = b then 1 else 0

omit [Fintype C] in
theorem δ_symm (a b : C) : δ a b = δ b a := by simp only [δ, eq_comm]

omit [Fintype C] in
@[simp] theorem δ_self (a : C) : δ a a = 1 := by simp [δ]

/-- A common angle increment, written as a relation among the three row weights. -/
def Step (Q d u v : ℝ) : Prop := v = u + d * (1 + Q * u + Q * u * v)

/-- Contributions of the two bonds on either side of an intermediate site. -/
def leg (a b : C) (u v : ℝ) (z : C) : ℝ :=
  (δ a z + u) * (1 + q C * v * δ b z)

theorem leg_split (a b : C) (u v : ℝ) (z : C) :
    leg a b u v z = δ a z + u + q C * v * (u + δ a b) * δ b z := by
  unfold leg
  by_cases h : b = z
  · subst z
    rw [δ_self]
    ring
  · simp [δ, h]

theorem leg_sum (a b : C) (u v : ℝ) :
    ∑ z, leg a b u v z = 1 + q C * u + q C * v * (u + δ a b) := by
  simp only [leg_split, sum_add_distrib, ← mul_sum]
  have hs (a : C) : ∑ z, δ a z = 1 := by simp [δ]
  simp [hs, q]

def glue (d : ℝ) (a b : C) : ℝ := 1 + q C * d * δ a b

theorem glue_pos {d : ℝ} (hd : 0 ≤ d) (a b : C) : 0 < glue d a b := by
  have h : 0 ≤ δ a b := by unfold δ; split <;> norm_num
  have hq : 0 ≤ q C := Nat.cast_nonneg _
  exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (mul_nonneg hq hd) h)

/-- The action of the identity plus d times the all-ones matrix reverses the two
weights on a leg, with a scalar depending only on the end colours. -/
theorem move (a b : C) {u v d : ℝ} (h : Step (q C) d u v) (z : C) :
    leg a b u v z + d * ∑ i, leg a b u v i =
      glue d a b * leg a b v u z := by
  unfold Step at h
  rw [leg_sum, leg_split, leg_split, glue]
  by_cases hab : a = b
  · subst b
    rw [δ_self]
    linear_combination (q C * δ a z - 1) * h
  · rw [show δ a b = 0 by simp [δ, hab]]
    linear_combination -h

def pair (a b c e : C) (u u' v v' : ℝ) :=
  ∑ z, leg a b u u' z * leg c e v' v z

/-- The same angle increment acts on two adjacent legs. -/
theorem switch_pair (a b c e : C) {u u' v v' d : ℝ}
    (hu : Step (q C) d u u') (hv : Step (q C) d v v') :
    glue d c e * pair a b c e u u' v v' = glue d a b * pair a b c e u' u v' v := by
  let X := leg a b u u'
  let Y := leg c e v v'
  calc
    _ = ∑ z, X z * (Y z + d * ∑ i, Y i) := by
      unfold pair
      rw [mul_sum]
      apply sum_congr rfl
      intro z _
      dsimp only [X, Y]
      rw [move _ _ hv]
      ring
    _ = ∑ z, (X z + d * ∑ i, X i) * Y z := by
      simp only [mul_add, add_mul, sum_add_distrib, ← sum_mul, ← mul_sum]
      ring
    _ = _ := by
      unfold pair
      conv_rhs => rw [mul_sum]
      apply sum_congr rfl
      intro z _
      dsimp only [X, Y]
      rw [move _ _ hu]
      ring

/-- A staggered row in the colour basis with two lists of weights. -/
def row (s : Equiv.Perm J) (u v : J → ℝ) : Matrix (J → C) (J → C) ℝ :=
  fun b a => ∏ i, (δ (a i) (b i) + u i) * (1 + q C * v i * δ (a (s i)) (b i))

/-- A product of two rows separates into independent one-colour sums.
The shifted indexing in the second list accounts for the staggering. -/
theorem product_rows (s : Equiv.Perm J) (u u' v v' : J → ℝ) (c a : J → C) :
    (row s v' (u' ∘ s) * row s u v : Matrix (J → C) (J → C) ℝ) c a =
      ∏ i, pair (a i) (c (s.symm i)) (c i) (a (s i)) (u i) (u' i) (v i) (v' i) := by
  unfold pair
  rw [Matrix.mul_apply, Fintype.prod_sum]
  refine sum_congr rfl fun b _ => ?_
  unfold row leg
  simp only [prod_mul_distrib, Function.comp_apply]
  have shift : (∏ i, (1 + q C * u' (s i) * δ (b (s i)) (c i))) =
      ∏ i, (1 + q C * u' i * δ (c (s.symm i)) (b i)) := by
    rw [← Equiv.prod_comp s (fun i => 1 + q C * u' i * δ (c (s.symm i)) (b i))]
    exact prod_congr rfl fun i _ => by simp only [Equiv.symm_apply_apply, δ_symm (c i)]
  rw [shift]
  have hv : (∏ i, (δ (b i) (c i) + v' i)) = ∏ i, (δ (c i) (b i) + v' i) :=
    prod_congr rfl fun i _ => by rw [δ_symm]
  rw [hv]
  ring

/-- Exchange of two inhomogeneous Potts transfers on a periodic row, for every
finite alphabet and any finite permutation of sites. -/
theorem exchange (s : Equiv.Perm J) {u u' v v' : J → ℝ} {d : ℝ}
    (hd : 0 ≤ d) (hu : ∀ i, Step (q C) d (u i) (u' i))
    (hv : ∀ i, Step (q C) d (v i) (v' i)) :
    (row s v' (u' ∘ s) * row s u v : Matrix (J → C) (J → C) ℝ) =
      row s v (u ∘ s) * row s u' v' := by
  ext c a
  rw [product_rows, product_rows]
  have hp : 0 < ∏ i, glue d (c i) (a (s i)) := prod_pos fun _ _ => glue_pos hd _ _
  refine mul_left_cancel₀ hp.ne' ?_
  have hh : (∏ i, glue d (c i) (a (s i))) = ∏ i, glue d (a i) (c (s.symm i)) := by
    rw [← Equiv.prod_comp s (fun i => glue d (a i) (c (s.symm i)))]
    refine prod_congr rfl fun i _ => ?_
    rw [Equiv.symm_apply_apply, glue, glue, δ_symm]
  conv_rhs => lhs; rw [hh]
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => switch_pair _ _ _ _ (hu i) (hv i)

end Quench.Potts
end
