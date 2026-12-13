import Kpz.Profile.ScatterStripKernel
import Kpz.Profile.ScatterLocalCrossing
import Kpz.Rows.Symmetry

/-!
# Finite rows in a complex strip

Scalar normalizations drop out of conjugation. This lets us use
polynomials for the rows and the ring inverse for their continuations
to complex rapidities.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound Kpz.Lax Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.LaxFamily
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

open Cut

variable {α : Type} [Fintype α] [DecidableEq α]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {u : E → ℂ} {z : E}

def inverseAction (M X : Matrix α α ℂ) := Ring.inverse M * X * M

lemma inverseAction_scaled {M U : Matrix α α ℂ} {c : ℂ} (hm : IsUnit M)
    (hu : Uᴴ * U = 1) (h : U = c • M) (X : Matrix α α ℂ) :
    inverseAction M X = Uᴴ * X * U := by
  have he : Ring.inverse M = c • Uᴴ := by
    apply hm.mul_right_cancel
    rw [Ring.inverse_mul_cancel _ hm, Matrix.smul_mul, ← Matrix.mul_smul, ← h, hu]
  rw [inverseAction, he, Matrix.smul_mul, Matrix.smul_mul, ← Matrix.mul_smul, ← h]

lemma differentiable_inverseAction {M : E → Matrix α α ℂ} (hm : DifferentiableAt ℂ M z)
    (hu : IsUnit (M z)) (X : Matrix α α ℂ) :
    DifferentiableAt ℂ (fun x => inverseAction (M x) X) z :=
  ((hm.inverse hu).mul (differentiableAt_const _)).mul hm

variable {d : ℕ} [NeZero d]
  {Z : Matrix (Fin d) (Fin d) (Matrix α α ℂ)} {b : ℝ}

lemma affine_unit (hZ : TwoPoint Z b) (hb : 1 ≤ b) {w : ℂ} (hw : w ∈ strip) :
    IsUnit (flatten (spectralFactor Z w 0)) := by
  have h : spectralFactor Z w 0 * (w • 1 - Complex.I • Z) = (w^2 + (b : ℂ)^2) • 1 := by
    rw [spectralFactor, zero_add, add_mul, mul_sub, mul_sub, smul_mul_smul_comm,
      smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one, hZ.square, Complex.I_mul_I, smul_smul,
      mul_comm Complex.I w, neg_one_mul, neg_smul, sub_neg_eq_add, ← sq, add_smul]
    abel
  apply IsUnit.map flatten
  apply isUnit_of_mul_isUnit_left (y := w • 1 - Complex.I • Z)
  rw [h, ← Algebra.algebraMap_eq_smul_one]
  exact (isUnit_iff_ne_zero.mpr (quadratic_nonzero hw hb)).map _

def polynomialRow (Z : Matrix (Fin d) (Fin d) (Matrix α α ℂ)) (w : ℂ) (r : ℕ) :=
  UgOf (r := r) (flatten (spectralFactor Z w 0))

lemma polynomialRow_unit (hZ : TwoPoint Z b) (hb : 1 ≤ b) {w : ℂ} (hw : w ∈ strip) (r : ℕ) :
    IsUnit (polynomialRow Z w r) := by
  apply List.prod_isUnit
  intro A hA
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hA
  exact (affine_unit hZ hb hw).map (thA i)

lemma differentiable_polynomialRow (Z : Matrix (Fin d) (Fin d) (Matrix α α ℂ))
    (hu : DifferentiableAt ℂ u z) (r : ℕ) :
    DifferentiableAt ℂ (fun x => polynomialRow Z (u x) r) z := by
  have h : DifferentiableAt ℂ (fun x => flatten (spectralFactor Z (u x) 0)) z := by
    simp only [spectralFactor, zero_add, map_add, map_smul, map_one]
    exact (hu.smul (differentiableAt_const _)).add (differentiableAt_const _)
  unfold polynomialRow UgOf
  induction lI r with
  | nil => exact differentiableAt_const _
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (((thA j).toLinearMap.toContinuousLinearMap.differentiableAt).comp z h).mul ih

lemma Ug_scaled (G : Gate α d) {w c : ℂ} (h : G.R = c • flatten (spectralFactor Z w 0))
    (r : ℕ) : G.Ug (r := r) = c ^ (lI r).length • polynomialRow Z w r := by
  unfold Gate.Ug polynomialRow UgOf
  induction lI r with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih, Gate.Rg, h, map_smul,
      smul_mul_smul_comm, _root_.pow_succ']

end Kpz.Profile.Scatter
