module

public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Linear identities under permutations of pairs

The permutations need only be transitive on the ordered pairs with
specified sectors. An identity that survives each permutation has
coefficients constant on every sector. We test the identity against
a difference of two energies over the finite group.
-/

@[expose] public section
noncomputable section

namespace Mbl.Nonresonance

open Finset

variable {ι κ : Type*} {G : Type*} [Group G] [MulAction G ι]

/-- The part of pair transitivity used in the test for linear relations. -/
structure Flexible (G : Type*) [Group G] [MulAction G ι] (s : ι → κ) : Prop where
  single : ∀ i j, s i = s j → ∃ g : G, g • i = j
  fixing : ∀ i j x, s i = s j → i ≠ x → j ≠ x → ∃ g : G, g • i = j ∧ g • x = x

/-- Transitivity on ordered pairs, with the images required to remain
in the indicated sectors. -/
structure PairAction (G : Type*) [Group G] [MulAction G ι] (s : ι → κ) : Prop where
  preserves : ∀ (g : G) (i : ι), s (g • i) = s i
  pair : ∀ i x j y, i ≠ x → j ≠ y → s i = s j → s x = s y →
    ∃ g : G, g • i = j ∧ g • x = y

variable {s : ι → κ} {E : ι → ℝ}

theorem PairAction.flexible (h : PairAction G s) : Flexible G s where
  single i j hs := by
    by_cases e : i = j
    · exact ⟨1, by simp [e]⟩
    obtain ⟨g, hg, _⟩ := h.pair i j j i e (Ne.symm e) hs hs.symm
    exact ⟨g, hg⟩
  fixing i j x hs hi hj := h.pair i x j x hi hj hs rfl

/-- Simplicity is needed only within each sector. -/
def SimpleWithin (s : ι → κ) (E : ι → ℝ) : Prop :=
  ∀ i j, s i = s j → E i = E j → i = j

variable [Fintype G]

private theorem sum_translate (f : G → ℝ) (g : G) :
    ∑ a : G, f (a * g) = ∑ a : G, f a :=
  Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun _ => rfl)

private theorem sum_shift (f : ι → ℝ) {i j : ι} (h : ∃ g : G, g • i = j) :
    ∑ a : G, f (a • i) = ∑ a : G, f (a • j) := by
  obtain ⟨g, rfl⟩ := h
  simpa only [mul_smul] using (sum_translate (fun a : G => f (a • i)) g).symm

private theorem sum_shift_fix (E : ι → ℝ) {i j x : ι}
    (h : ∃ g : G, g • i = j ∧ g • x = x) :
    ∑ a : G, E (a • x) * (E (a • i) - E (a • j)) = 0 := by
  obtain ⟨g, rfl, hg⟩ := h
  simp_rw [mul_sub]
  rw [sum_sub_distrib]
  apply sub_eq_zero.mpr
  simpa only [mul_smul, hg] using
    (sum_translate (fun a : G => E (a • x) * E (a • i)) g).symm

private def weight (G : Type*) [Fintype G] [Group G] [MulAction G ι] (E : ι → ℝ)
    (i j x : ι) := ∑ a : G, E (a • x) * (E (a • i) - E (a • j))

private theorem sum_weights (E : ι → ℝ) {i j : ι} (h : ∃ g : G, g • i = j) :
    weight G E i j i + weight G E i j j = 0 := by
  unfold weight
  rw [← sum_add_distrib]
  trans ∑ a : G, (E (a • i) ^ 2 - E (a • j) ^ 2)
  · exact sum_congr rfl fun a _ => by ring
  rw [sum_sub_distrib, sum_shift (fun x => E x ^ 2) h, sub_self]

private theorem weight_nonzero (E : ι → ℝ) {i j : ι} (h : ∃ g : G, g • i = j)
    (he : E i ≠ E j) : weight G E i j i ≠ 0 := by
  have hsum := sum_weights E h
  have hpos : 0 < weight G E i j i - weight G E i j j := by
    unfold weight
    rw [← sum_sub_distrib]
    have hp : 0 < ∑ a : G, (E (a • i) - E (a • j)) ^ 2 := by
      refine sum_pos' (fun _ _ => sq_nonneg _) ⟨1, mem_univ _, ?_⟩
      simp only [one_smul]
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr he)
    refine hp.trans_eq (sum_congr rfl fun _ _ => ?_)
    ring
  linarith

variable [Fintype ι]

/-- Any affine relation preserved by the group has constant coefficients
in each sector, even if different sector permutations are linked. -/
theorem Flexible.constant (h : Flexible G s) (he : SimpleWithin s E)
    {c : ι → ℝ} {b : ℝ} (hid : ∀ g : G, ∑ i, c i * E (g • i) = b)
    (i j : ι) (hs : s i = s j) : c i = c j := by
  classical
  by_cases e : i = j
  · exact congrArg c e
  have hshift := h.single i j hs
  have hzero : ∑ x, c x * weight G E i j x = 0 := by
    unfold weight
    simp_rw [mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul, hid, ← mul_sum, sum_sub_distrib, sum_shift E hshift, sub_self,
      mul_zero]
  have hred : c i * weight G E i j i + c j * weight G E i j j = 0 := by
    rw [← hzero]
    trans ∑ x ∈ ({i, j} : Finset ι), c x * weight G E i j x
    · rw [sum_pair e]
    apply sum_subset (subset_univ _)
    intro x _ hx
    have hi : i ≠ x := fun t => hx (by simp [t])
    have hj : j ≠ x := fun t => hx (by simp [t])
    exact mul_eq_zero_of_right _ (sum_shift_fix E (h.fixing i j x hs hi hj))
  have hw := weight_nonzero E hshift (fun t => e (he i j hs t))
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (c i - c j) * weight G E i j i = 0 by
    linear_combination hred - c j * sum_weights E hshift)).resolve_right hw

end Mbl.Nonresonance
