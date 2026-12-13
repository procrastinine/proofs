import Kpz.Profile.ScatterSquare
import Kpz.Profile.ScatterCovariant

/-!
# The two eigenvalues of the rectangular generator

On the cyclic representation the full block matrix satisfies the
quadratic polynomial with roots s and −a. Centering those roots gives
the scalar square used for the coupling and for factor recovery.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix

namespace Kpz.Profile.Scatter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d a s : ℕ}

namespace RectangleModule

variable (R : RectangleModule ι d a s)

theorem square (ha : a ≤ d) :
    R.X * R.X = ((s : ℂ) - a) • R.X + ((a : ℂ) * s) • 1 := by
  rw [← sub_eq_zero, ← sub_sub]
  refine R.cyclic.vanish (((R.bracket.mul R.bracket).sub
    (R.bracket.smul _)).sub (Brackets.one.smul _)) ?_
  intro i j
  rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
    sub_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, R.toPrimitive.square_vector ha]
  by_cases h : i = j
  · subst j
    rw [Matrix.one_apply_eq, one_mulVec, ite_eq_left rfl]
    abel
  rw [Matrix.one_apply_ne h, zero_mulVec, ite_eq_right h, smul_zero]
  abel

def centered := R.X - (((s : ℂ) - a) / 2) • 1

def halfWidth (a s : ℕ) : ℝ := ((s : ℝ) + a) / 2

lemma centered_quadratic (ha : a ≤ d) : TwoPoint R.centered (halfWidth a s) := by
  constructor
  · have hh : R.centeredᴴ = R.centered := by
      simp [centered, R.herm]
    intro i j
    exact congrArg (fun A => A j i) hh
  rw [centered, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one,
    R.square ha]
  unfold halfWidth
  push_cast
  module

lemma centered_cyclic : Cyclic R.centered R.ξ := by
  intro K hv hs
  apply R.cyclic K hv
  have h := hs.add (Stable.one.smul (((s : ℂ) - a) / 2))
  rwa [centered, sub_add_cancel] at h

def evaluation (ha : a ≤ d) : Evaluation ι (Fin d) (halfWidth a s) where
  Z := R.centered
  ξ := R.ξ
  weight i := level a s i - ((s : ℝ) - a) / 2
  quadratic := R.centered_quadratic ha
  bracket := R.bracket.shift _
  unit := R.unit
  highest := by
    have h := R.toPrimitive.highest.shift (((s : ℂ) - a) / 2)
    push_cast
    exact h
  cyclic := R.centered_cyclic

end RectangleModule

end Kpz.Profile.Scatter
