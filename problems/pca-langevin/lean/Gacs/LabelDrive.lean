import Gacs.LocalRead

/-!
# One coherent drive for overlapping alternatives

A blank label is coupled to all candidate labels at once. Each summand
is a skew map with norm at most one. Its action on a string can be
chosen separately for each label, including after a partial read.
-/

noncomputable section
open Finset

namespace Gacs.Feedback

variable {J X : Type*} [Fintype X] [DecidableEq J]

abbrev Wave (J X : Type*) := Option J → X → ℝ

def turn (j : J) (c : Coupling X) : Wave J X →ₗ[ℝ] Wave J X where
  toFun v
    | none => -(c.rev (v (some j)))
    | some i => if i = j then c.fwd (v none) else 0
  map_add' v w := by
    funext i
    cases i with
    | none => simp [add_comm]
    | some i => by_cases h : i = j <;> simp [h]
  map_smul' s v := by
    funext i
    cases i with
    | none => simp
    | some i => by_cases h : i = j <;> simp [h]

@[simp] theorem blank_turn (j : J) (c : Coupling X) (v : Wave J X) :
    turn j c v none = -(c.rev (v (some j))) := rfl

@[simp] theorem active_turn (i j : J) (c : Coupling X) (v : Wave J X) :
    turn j c v (some i) = if i = j then c.fwd (v none) else 0 := rfl

variable [Fintype J]

def energy (v : Wave J X) := ∑ i, mass (v i)

def dotWave (u v : Wave J X) := ∑ i, pair (u i) (v i)

@[simp] theorem mass_zero : mass (0 : X → ℝ) = 0 := by simp [mass]

@[simp] theorem mass_neg (v : X → ℝ) : mass (-v) = mass v := by simp [mass]

theorem mass_smul (s : ℝ) (v : X → ℝ) : mass (s • v) = s ^ 2 * mass v := by
  simp [mass, mul_pow, mul_sum]

omit [DecidableEq J] in
theorem energy_sum (v : Wave J X) :
    energy v = mass (v none) + ∑ j, mass (v (some j)) := Fintype.sum_option _

theorem turn_cost (j : J) (c : Coupling X) (v : Wave J X) :
    energy (turn j c v) ≤ energy v := by
  have he : (∑ i, mass (turn j c v (some i))) = mass (c.fwd (v none)) := by
    rw [sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  rw [energy_sum, energy_sum v, he, blank_turn, mass_neg, add_comm]
  refine add_le_add (c.left _) ((c.right _).trans ?_)
  exact single_le_sum (f := fun i => mass (v (some i)))
    (fun i _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ j)

theorem skew (j : J) (c : Coupling X) (u v : Wave J X) :
    dotWave u (turn j c v) = - dotWave (turn j c u) v := by
  have p (a b : X → ℝ) : pair a b = pair b a := by simp [pair, mul_comm]
  have h₁ : (∑ i, pair (u (some i)) (turn j c v (some i))) =
      pair (u (some j)) (c.fwd (v none)) := by
    rw [sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi, pair]
    · simp
  have h₂ : (∑ i, pair (turn j c u (some i)) (v (some i))) =
      pair (c.fwd (u none)) (v (some j)) := by
    rw [sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi, pair]
    · simp
  unfold dotWave
  rw [Fintype.sum_option, Fintype.sum_option, h₁, h₂, blank_turn, blank_turn, c.dual,
    p (c.fwd _), c.dual, p (u none)]
  simp only [pair, Pi.neg_apply, neg_mul, sum_neg_distrib]
  ring

def drive (c : J → Coupling X) (h : ℝ) : Wave J X →ₗ[ℝ] Wave J X :=
  h • ∑ j, turn j (c j)

theorem apply_drive (c : J → Coupling X) (h : ℝ) (v : Wave J X) (i : Option J) :
    drive c h v i = h • ∑ j, turn j (c j) v i := by
  simp only [drive, Wave, LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply, Finset.sum_apply]

theorem drive_blank (c : J → Coupling X) (h : ℝ) (v : Wave J X) :
    drive c h v none = h • ∑ j, -((c j).rev (v (some j))) := by
  rw [apply_drive]
  simp only [blank_turn]

theorem drive_some (c : J → Coupling X) (h : ℝ) (v : Wave J X) (i : J) :
    drive c h v (some i) = h • (c i).fwd (v none) := by
  rw [apply_drive]
  simp

end Gacs.Feedback
