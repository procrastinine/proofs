module

public import Mbl.Probability.JetState

/-!
# Hellmann–Feynman identities for mixed derivatives

The derivative in one direction is an expectation. Its further mixed
derivatives are obtained by distributing all remaining labels between
the two vectors. This follows from the equations alone and does not
require a spectral gap.
-/

@[expose] public section
noncomputable section

open Finset Matrix

namespace Mbl.Probability

variable {α ι : Type*} [DecidableEq α] [Fintype ι]

namespace Jet

/-- Values of the Hamiltonian and its mixed derivatives for affine
perturbations. Repeated directions use different labels. -/
def affine {R : Type*} [AddCommMonoid R] (H : Matrix ι ι R) (C : α → Matrix ι ι R) (S : Finset α) :=
  if S = ∅ then H else if S.card = 1 then ∑ i ∈ S, C i else 0

omit [Fintype ι] in
@[simp] lemma affine_empty {R : Type*} [AddCommMonoid R] (H : Matrix ι ι R) (C : α → Matrix ι ι R) :
    affine H C ∅ = H := by simp [affine]

omit [Fintype ι] in
lemma affine_insert {R : Type*} [AddCommMonoid R] (H : Matrix ι ι R) (C : α → Matrix ι ι R)
    {i : α} {S : Finset α} (hi : i ∉ S) :
    affine H C (insert i S) = if S = ∅ then C i else 0 := by
  by_cases h : S = ∅
  · simp [affine, h]
  · simp [affine, h, card_insert_of_notMem hi]

omit [Fintype ι] in
@[simp] lemma affine_singleton {R : Type*} [AddCommMonoid R] (H : Matrix ι ι R) (C : α → Matrix ι ι R) (i : α) :
    affine H C {i} = C i := by simp [affine]

omit [Fintype ι] in
lemma affine_hermitian {H : Matrix ι ι ℂ} {C : α → Matrix ι ι ℂ}
    (hH : H.IsHermitian) (hC : ∀ i, (C i).IsHermitian) (S : Finset α) :
    (affine H C S).IsHermitian := by
  rcases eq_empty_or_nonempty S with rfl | ⟨i,hi⟩
  · rwa [affine_empty]
  · rw [← insert_erase hi, affine_insert _ _ (notMem_erase _ _)]
    split
    · exact hC _
    · exact Matrix.isHermitian_zero

omit [Fintype ι] in
lemma affine_line {A : ℝ → Matrix ι ι ℂ} {V : Matrix ι ι ℂ} (C : α → Matrix ι ι ℂ)
    (h : ∀ x y, A x - A y = ((x - y : ℝ) : ℂ) • V) (x y : ℝ) (T : Finset α) :
    affine (A x) C T - affine (A y) C T = if T = ∅ then ((x - y : ℝ) : ℂ) • V else 0 := by
  by_cases hT : T = ∅ <;> simp [affine, hT, h]

lemma overlap_add (u v w : Finset α → ι → ℂ) (S : Finset α) :
    overlap u (v + w) S = overlap u v S + overlap u w S := by
  simp only [overlap, pair, Pi.add_apply, dotProduct_add, sum_add_distrib]

end Jet

open Jet

namespace JetState

variable {H : Finset α → Matrix ι ι ℂ} (p : JetState H)

theorem hellmann (hH : ∀ T, (H T).IsHermitian) {i : α} {S : Finset α} (hi : i ∉ S) :
    (p.energy (insert i S) : ℂ) =
      pair (fun T U => transition p.vec p.vec (H (insert i T)) U) S := by
  let dH := fun T => H (insert i T)
  let de := fun T => p.energy (insert i T)
  let w := fun T => p.vec (insert i T)
  have he (T : Finset α) (hT : T ⊆ S) :
      (action dH p.vec + action H w) T = (scale de p.vec + scale p.energy w) T := by
    have e := congrFun p.eigen (insert i T)
    have ht : i ∉ T := fun h => hi (hT h)
    rw [action, pair_insert ht, scale, pair_insert ht] at e
    exact e
  have hu : overlap p.vec (action dH p.vec + action H w) S =
      overlap p.vec (scale de p.vec + scale p.energy w) S :=
    pair_congr fun _ _ _ hT => by rw [he _ hT]
  rw [overlap_add, overlap_add, overlap_action_right, overlap_action_right,
    p.left hH, overlap_scale_right, overlap_scale_right] at hu
  have hc := add_right_cancel hu
  have hn (T U : Finset α) : (de T : ℂ) * overlap p.vec p.vec U =
      if U = ∅ then (de T : ℂ) else 0 := by
    rw [p.unit]
    split <;> simp
  simp only [hn, pair_right_zero] at hc
  exact hc.symm

theorem affine_hellmann {A : Matrix ι ι ℂ} {C : α → Matrix ι ι ℂ}
    (p : JetState (affine A C)) (hA : A.IsHermitian) (hC : ∀ i, (C i).IsHermitian)
    {i : α} {S : Finset α} (hi : i ∉ S) :
    (p.energy (insert i S) : ℂ) = transition p.vec p.vec (C i) S := by
  rw [p.hellmann (affine_hermitian hA hC) hi,
    ← pair_left_zero S (transition p.vec p.vec (C i))]
  refine pair_congr fun T hT U _ => ?_
  rw [affine_insert _ _ (show i ∉ T from fun h => hi (hT h))]
  split <;> simp

end JetState

end Mbl.Probability
