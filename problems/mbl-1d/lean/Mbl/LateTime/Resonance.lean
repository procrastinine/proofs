module

public import Mbl.LateTime.Phase

/-!
# Operator averages with two evolving factors

For an arbitrary Hamiltonian only the zero frequencies contribute.
The formula simplifies when each equality of two pair sums comes
from a permutation. It suffices to check that condition on those
paths whose three matrix elements are all nonzero.
-/

@[expose] public section
noncomputable section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace Mbl.LateTime

open Memory

variable {ι : Type*} {E : ι → ℝ} {X Y Z : Matrix ι ι ℂ}

/-- Equality of pair sums, including coincident indices, determines
the pair up to order. -/
def Nonresonant (E : ι → ℝ) : Prop :=
  ∀ i j k l, E i + E k = E j + E l → (i = j ∧ k = l) ∨ (i = l ∧ k = j)

/-- The corresponding local condition for a product X(t) Y Z(t),
where X, Y, Z are given in energy coordinates. -/
def NonresonantOn (E : ι → ℝ) (X Y Z : Matrix ι ι ℂ) : Prop :=
  ∀ i j k l, E i + E k = E j + E l → X i j * Y j k * Z k l ≠ 0 →
    (i = j ∧ k = l) ∨ (i = l ∧ k = j)

theorem Nonresonant.injective (h : Nonresonant E) : Function.Injective E := by
  intro i j he
  exact (h i j i j (by rw [he])).elim And.left And.left

theorem Nonresonant.on (h : Nonresonant E) (X Y Z : Matrix ι ι ℂ) :
    NonresonantOn E X Y Z := fun i j k l he _ => h i j k l he

variable [Fintype ι]

/-- Retain every path of zero total frequency, also in the presence
of energy degeneracies or equal nonzero gaps. -/
def resonantPart (E : ι → ℝ) (X Y Z : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i l => ∑ k, ∑ j,
    if E i + E k = E j + E l then X i j * Y j k * Z k l else 0

variable [DecidableEq ι]

/-- Contributions from the two permutations of a pair. Splitting into
diagonal and off-diagonal entries counts the common term just once. -/
def pairPart (X Y Z : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i l => if i = l then ∑ j, X i j * Y j j * Z j i else X i i * Y i l * Z l l

theorem NonresonantOn.resonantPart_eq (h : NonresonantOn E X Y Z) :
    resonantPart E X Y Z = pairPart X Y Z := by
  ext i l
  rw [resonantPart, pairPart, of_apply, of_apply]
  by_cases hil : i = l
  · subst l
    rw [ite_eq_left rfl]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_eq_single_of_mem k (mem_univ _), ite_eq_left (add_comm _ _)]
    intro j _ hj
    split
    · next he =>
      by_contra hn
      rcases h i j k i he hn with ⟨h₁,h₂⟩ | ⟨_,h₁⟩
      · exact hj (h₁.symm.trans h₂.symm)
      · exact hj h₁.symm
    · rfl
  · rw [ite_eq_right hil, sum_eq_single_of_mem l (mem_univ _)]
    · rw [sum_eq_single_of_mem i (mem_univ _), ite_eq_left rfl]
      intro j _ hj
      split
      · next he =>
        by_contra hn
        exact hj ((h i j l l he hn).resolve_right fun hh => hil hh.1).1.symm
      · rfl
    · intro k _ hk
      refine sum_eq_zero fun j _ => ?_
      split
      · next he =>
        by_contra hn
        exact hk ((h i j k l he hn).resolve_right fun hh => hil hh.1).2
      · rfl

lemma pairPart_zero (hx : ∀ i, X i i = 0) (hy : ∀ i, Y i i = 0) (Z : Matrix ι ι ℂ) :
    pairPart X Y Z = 0 := by ext i j; simp [pairPart, hx, hy]

variable {H U : Matrix ι ι ℂ}

private lemma product_entry (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (A B C : Matrix ι ι ℂ) (i l : ι) :
    HasMean (fun t => coords U (orbit H A t * B * orbit H C t) i l)
      (resonantPart E (coords U A) (coords U B) (coords U C) i l) := by
  simp only [coords_mul hU, Matrix.mul_apply, coords_orbit_apply hU hE,
    sum_mul, resonantPart, of_apply]
  refine HasMean.sum univ fun k _ => HasMean.sum univ fun j _ => ?_
  have hw : E i - E j + (E k - E l) = 0 ↔ E i + E k = E j + E l := by constructor <;> intro h <;> linarith
  have hh := phase_weight (E i - E j + (E k - E l))
    (coords U A i j * coords U B j k * coords U C k l)
  rw [if_congr hw rfl rfl] at hh
  convert hh using 1
  funext t
  rw [phase_add, phase, phase]
  ring

/-- Entrywise integration followed by a change of basis gives the
limit in operator norm. -/
theorem product_mean (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (A B C : Matrix ι ι ℂ) :
    HasMean (fun t => orbit H A t * B * orbit H C t)
      (coords (star U) (resonantPart E (coords U A) (coords U B) (coords U C))) :=
  HasMean.of_basis hU (HasMean.of_entries (product_entry hU hE A B C))

theorem pair_mean (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    {A B C : Matrix ι ι ℂ}
    (hr : NonresonantOn E (coords U A) (coords U B) (coords U C)) :
    HasMean (fun t => orbit H A t * B * orbit H C t)
      (coords (star U) (pairPart (coords U A) (coords U B) (coords U C))) :=
  hr.resonantPart_eq ▸ product_mean hU hE A B C

end Mbl.LateTime
