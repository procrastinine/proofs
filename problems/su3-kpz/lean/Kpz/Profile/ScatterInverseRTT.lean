import Kpz.Profile.ScatterResonance
import Kpz.Profile.ScatterRTTDefect

/-!
# Inverse RTT for Hermitian factors of adjacent radii

The possible commutation defect is skew-adjoint. The constant RTT
relation forces the total generator to exchange its site columns.
At a unit difference of the two radii this determines both separate
actions, so the square of the defect vanishes. Consequently the two
factors define commuting representations of the matrix-unit brackets.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix

namespace Kpz.Profile.Scatter

namespace Recovery

variable {d A : Type} [Fintype d] [DecidableEq d] [Ring A] [Algebra ℂ A] {b : ℂ}
  {X Y : Matrix d d A}

lemma site_saturation (h : RTT (X+Y) (X*Y)) (hu : IsUnit (X+Y)) (hy : Y*Y = b • 1) :
    first (X+Y) * defect X Y = turn (defect X Y) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  have he := h.interaction_swap hu hy i j k l
  simp only [Matrix.mul_apply, interaction_apply] at he
  rw [first_mul, turn_apply]
  simp only [defect_apply]
  exact he

lemma defect_switch (h : RTT (X+Y) (X*Y)) (hu : IsUnit (X+Y))
    (hy : Y*Y = b • 1) (i j k l : d) :
    defect X Y (i,k) (j,l) = -defect X Y (k,i) (l,j) := by
  rw [defect_apply, defect_apply, ← interaction_apply, ← interaction_apply]
  exact h.interaction_antisymm hu hy i j k l

lemma second_action (h : RTT (X+Y) (X*Y)) (hu : IsUnit (X+Y))
    (hy : Y*Y = b • 1) {c : ℂ}
    (he : first Y * defect X Y = -(c • turn (defect X Y))) :
    second Y * defect X Y = -(c • turn (defect X Y)) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  have hp := congrArg (fun Z : Matrix (d × d) (d × d) A => Z (k,i) (l,j)) he
  rw [first_mul, Matrix.neg_apply, Matrix.smul_apply, turn_apply] at hp
  rw [second_mul, Matrix.neg_apply, Matrix.smul_apply, turn_apply, defect_switch h hu hy i l k j]
  simp only [defect_switch h hu hy i j _ l, mul_neg, Finset.sum_neg_distrib, hp,
    neg_neg, smul_neg]

end Recovery

namespace RTT

open Recovery

variable {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι]
  {X Y : Matrix d d (Matrix ι ι ℂ)} {r : ℝ}

theorem adjacent_independent (h : RTT (X+Y) (X*Y)) (hu : IsUnit (X+Y))
    (hx : X * X = ((r : ℂ)+1)^2 • 1) (hy : Y * Y = (r : ℂ)^2 • 1)
    (hx' : Xᴴ = X) (hy' : Yᴴ = Y) : Independent X Y := by
  obtain ⟨h₁,h₂⟩ := forced_actions hx hy hx' hy' (site_saturation h hu hy)
  exact independence (skew_square (defect_skew hx' hy')
    (collapsed_defect h₁ (second_action h hu hy h₂)))

theorem adjacent_brackets (h : RTT (X+Y) (X*Y)) (hu : IsUnit (X+Y))
    (hx : X * X = ((r : ℂ)+1)^2 • 1) (hy : Y * Y = (r : ℂ)^2 • 1)
    (hx' : Xᴴ = X) (hy' : Yᴴ = Y) :
    Brackets X X ∧ Brackets Y Y ∧ Independent X Y := by
  have hi := h.adjacent_independent hu hx hy hx' hy'
  refine ⟨?_, ?_, hi⟩
  · intro i j k l
    have he := h.recover_left hu hy i j k l
    rw [Matrix.add_apply, Matrix.add_mul, Matrix.mul_add, (hi k l i j).eq,
      add_sub_add_right_eq_sub] at he
    exact he
  intro i j k l
  have he := h.recover_right hu (show (X+Y)*Y = X*Y + (r : ℂ)^2 • 1 by
    rw [Matrix.add_mul, hy]) i j k l
  rw [Matrix.add_apply, Matrix.add_mul, Matrix.mul_add, (hi i j k l).eq,
    add_sub_add_left_eq_sub] at he
  exact he

end RTT

end Kpz.Profile.Scatter
