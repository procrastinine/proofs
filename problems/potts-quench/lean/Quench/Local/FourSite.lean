module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Abel

/-!
# The four-site partition test

Reversing the order and taking adjoints in two of the four bonds makes
the difference a faithful square of a commutator. We first allow a
nonunital algebra, as for compact transfer operators. The estimate on
the exterior below only uses the norm of the complementary contraction.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.LocalQuench

open Matrix
open scoped ComplexOrder

section Test

variable {A T : Type*} [NonUnitalRing A] [StarRing A] [AddCommGroup T]

/-- The two cross traces need not be identified in a complex algebra. -/
def four (t : A →+ T) (d e : A) : T :=
  t (star e * star d * (d * e)) + t (star d * star e * (e * d)) -
  t (star e * star d * (e * d)) - t (star d * star e * (d * e))

theorem four_eq_square (t : A →+ T) (d e : A) :
    four t d e = t (star (d * e - e * d) * (d * e - e * d)) := by
  simp only [four, star_sub, star_mul, sub_mul, mul_sub, map_sub]
  abel

/-- Faithfulness is needed only on the span of products of two transfers. -/
theorem four_zero_iff (t : A →+ T) (d e : A)
    (hf : ∀ x : A, x = d * e - e * d → t (star x * x) = 0 → x = 0) :
    four t d e = 0 ↔ Commute d e := by
  rw [four_eq_square]
  refine ⟨fun h => sub_eq_zero.mp (hf _ rfl h), ?_⟩
  intro h
  rw [h.eq, sub_self, mul_zero, map_zero]

end Test

section Finite

variable {n : Type*} [Fintype n]

/-- A finite transfer can be tested with the ordinary matrix trace. -/
def tr : Matrix n n ℂ →+ ℂ where
  toFun := Matrix.trace
  map_zero' := Matrix.trace_zero _ _
  map_add' := Matrix.trace_add

theorem matrix_four (d e : Matrix n n ℂ) :
    four tr d e = 0 ↔ Commute d e := by
  apply four_zero_iff
  intro x _ h
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h

theorem matrix_four_nonneg (d e : Matrix n n ℂ) : 0 ≤ four tr d e := by
  rw [four_eq_square]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg

theorem symmetric_four (d e : Matrix n n ℂ) (hd : star d = d) (he : star e = e) :
    four tr d e = 2 * ((d * d * (e * e)).trace - (d * e * (d * e)).trace) := by
  rw [four, hd, he]
  change (e * d * (d * e)).trace + (d * e * (e * d)).trace -
    (e * d * (e * d)).trace - (d * e * (d * e)).trace = _
  rw [Matrix.mul_assoc e d, Matrix.trace_mul_comm e (d * (d * e)),
    Matrix.mul_assoc d e (e * d), ← Matrix.mul_assoc e e d,
    ← Matrix.mul_assoc d (e * e) d, Matrix.trace_mul_comm (d * (e * e)) d,
    Matrix.mul_assoc e d, Matrix.trace_mul_comm e (d * (e * d))]
  simp only [Matrix.mul_assoc, two_mul]
  abel

end Finite

section Products

variable {A D : Type*} [Monoid A]

/-- A gap is read in spatial order, with the identity for an empty gap. -/
def gap (B : D → A) (l : List D) := (l.map B).prod

theorem commute_iff_reorder (B : D → A) :
    (∀ d e, Commute (B d) (B e)) ↔ ∀ l k : List D, l.Perm k → gap B l = gap B k := by
  constructor
  · intro h l k p
    apply (p.map B).prod_eq'
    exact List.pairwise_map.mpr (List.pairwise_of_forall fun a b => h a b)
  · intro h d e
    have r := h _ _ (List.Perm.swap e d [])
    simpa [gap, Commute, SemiconjBy] using r

theorem exterior_right (B : D → A) (P : A) (h : ∀ d, B d * P = P) (l : List D) :
    gap B l * P = P := by
  induction l with
  | nil => simp [gap]
  | cons d l ih =>
    change B d * gap B l * P = P
    rw [mul_assoc, ih, h]

theorem exterior_left (B : D → A) (P : A) (h : ∀ d, P * B d = P) (l : List D) :
    P * gap B l = P := by
  induction l with
  | nil => simp [gap]
  | cons d l ih =>
    change P * (B d * gap B l) = P
    rw [← mul_assoc, h, ih]

/-- Arbitrary matrices at the marks, arbitrary exteriors, and independent
permutations in all gaps. -/
theorem marked_agreement (B : D → A) (P : A)
    (h : ∀ d e, Commute (B d) (B e))
    (hl : ∀ d, P * B d = P) (hr : ∀ d, B d * P = P)
    {ι : Type*} (marks : List ι) (M : ι → A)
    (l k : ι → List D) (hk : ∀ i, (l i).Perm (k i))
    (left right left' right' : List D) :
    P * gap B left * (marks.map fun i => M i * gap B (l i)).prod * (gap B right * P) =
    P * gap B left' * (marks.map fun i => M i * gap B (k i)).prod * (gap B right' * P) := by
  simp only [exterior_right B P hr, exterior_left B P hl,
    fun i => (commute_iff_reorder B).mp h _ _ (hk i)]

end Products

section Exterior

variable {A D : Type*} [NormedRing A]

/-- Only the two-sided fixed projection is used, with no commutation among
successive factors on its complement. -/
theorem exterior_factorization (B : D → A) (P : A)
    (hp : P * P = P) (hl : ∀ d, P * B d = P) (hr : ∀ d, B d * P = P)
    (l : List D) (hne : l ≠ []) :
    gap B l - P = gap (fun d => B d - P) l := by
  induction l with
  | nil => contradiction
  | cons d l ih =>
    by_cases h : l = []
    · simp [h, gap]
    change B d * gap B l - P = (B d - P) * gap (fun d => B d - P) l
    rw [← ih h, sub_mul, mul_sub, mul_sub, hr, exterior_left B P hl, hp, sub_self, sub_zero]

theorem exterior_bound (B : D → A) (P : A)
    (hp : P * P = P) (hl : ∀ d, P * B d = P) (hr : ∀ d, B d * P = P)
    {r : ℝ} (hn : 0 ≤ r) (h : ∀ d, ‖B d - P‖ ≤ r)
    (l : List D) (hne : l ≠ []) : ‖gap B l - P‖ ≤ r ^ l.length := by
  rw [exterior_factorization B P hp hl hr l hne]
  induction l with
  | nil => contradiction
  | cons d l ih =>
    by_cases hh : l = []
    · simpa [hh, gap] using h d
    rw [List.length_cons, pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_mul (h d) (ih hh) (norm_nonneg _) hn)

theorem exterior_limit (B : D → A) (P : A)
    (hp : P * P = P) (hl : ∀ d, P * B d = P) (hr : ∀ d, B d * P = P)
    {r : ℝ} (hn : 0 ≤ r) (h : ∀ d, ‖B d - P‖ ≤ r) (hr₁ : r < 1)
    (l : ℕ → List D) (hs : Tendsto (fun n => (l n).length) atTop atTop) :
    Tendsto (fun n => gap B (l n)) atTop (𝓝 P) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ?_ ((tendsto_pow_atTop_nhds_zero_of_lt_one hn hr₁).comp hs)
  filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hlen
  exact exterior_bound B P hp hl hr hn h _ (List.length_pos_iff.mp hlen)

end Exterior

end Quench.LocalQuench
end
