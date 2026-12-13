module

public import Quench.Potts.ColumnRatio

/-!
# Colour symmetry of a spatial column

A simultaneous permutation of the colours on both columns preserves
each matrix element. Thus the diagonal of any power has a uniform
marginal at each marked time and any centred colour probe has zero
trace, including when one time interval has length zero.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts

open Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] {J : Type*} [Fintype J] [DecidableEq J]

def ColourInvariant (A : Matrix (J → C) (J → C) ℝ) : Prop :=
  ∀ (e : Equiv.Perm C) (a b : J → C), A (e ∘ a) (e ∘ b) = A a b

namespace ColourInvariant

variable {A : Matrix (J → C) (J → C) ℝ} (h : ColourInvariant A)
include h

theorem pow (n : ℕ) : ColourInvariant (A^n) := by
  induction n with
  | zero =>
    intro e a b
    simp [Matrix.one_apply, funext_iff]
  | succ n ih =>
    intro e a b
    rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp ((Equiv.refl J).arrowCongr e)]
    refine sum_congr rfl fun c _ => ?_
    change (A^n) (e ∘ a) (e ∘ c) * A (e ∘ c) (e ∘ b) = _
    rw [h e, ih e]

theorem marginal (i : J) (c d : C) :
    (∑ a, if a i = c then A a a else 0) =
      ∑ a, if a i = d then A a a else 0 := by
  let e := Equiv.swap c d
  have he : e c = d := Equiv.swap_apply_left _ _
  rw [← Equiv.sum_comp ((Equiv.refl J).arrowCongr e)
    (fun a => if a i = d then A a a else 0)]
  refine sum_congr rfl fun a _ => ?_
  change _ = if e (a i) = d then A (e ∘ a) (e ∘ a) else 0
  rw [h e, ← he]
  simp

theorem centred [Nonempty C] {f : C → ℝ} (hf : ∑ c, f c = 0) (i : J) :
    trace (diagonal (fun a : J → C => f (a i)) * A) = 0 := by
  obtain ⟨d⟩ := (inferInstance : Nonempty C)
  calc
    _ = ∑ c, f c * ∑ a, if a i = c then A a a else 0 := by
      simp only [Finset.mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      simp only [sum_ite_eq, mem_univ, ite_true, Matrix.trace, diag_apply, Matrix.diagonal_mul]
    _ = ∑ c, f c * ∑ a, if a i = d then A a a else 0 :=
      sum_congr rfl fun c _ => congrArg (f c * ·) (h.marginal i c d)
    _ = 0 := by rw [← Finset.sum_mul, hf, zero_mul]

end ColourInvariant

variable {n : ℕ}

omit [Fintype C] in
theorem columnWeight_invariant (d : Fin n → ℝ) (e : Equiv.Perm C) (a : Fin n → C) :
    columnWeight d (e ∘ a) = columnWeight d a := by
  simp [columnWeight, δ]

theorem column_invariant (d : Fin n → ℝ) : ColourInvariant (column (C := C) d) := by
  intro e a b
  simp [column, columnWeight_invariant, δ]

namespace Spatial

theorem invariant (e t u : ℝ) (k : ℕ) : ColourInvariant (transfer C e t u k) := by
  intro g a b
  rw [transfer, Matrix.smul_apply, Matrix.smul_apply, column_invariant _ g]

theorem centred [Nonempty C] (e t u : ℝ) (k : ℕ) {f : C → ℝ} (hf : ∑ c, f c = 0)
    (i : Fin (width k)) (l : ℕ) :
    trace (Twist.site i f * transfer C e t u k ^ l) = 0 :=
  ((invariant e t u k).pow l).centred hf i

end Spatial

end Quench.Potts
