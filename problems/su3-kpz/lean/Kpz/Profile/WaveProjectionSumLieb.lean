module

public import Kpz.Profile.WaveProjectionSumConvex

/-!
# Trace-exponential concavity for complex matrices

For each positive definite input the maximizing matrix is the
exponential of the sum of a fixed Hermitian matrix and the input's
logarithm. Testing a convex combination of the two maximizers at
the mixed input gives concavity.
-/

@[expose] public section

noncomputable section

open Matrix NormedSpace
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.ProjectionSum

variable {n : ℕ}

open Set

variable {A B C X : Operator n}

def potential (A B : Operator n) := traceExp (A + CFC.log B)

lemma exp_positive (ha : A.IsHermitian) : (exp A).PosDef := by
  let +nondep : NormedAlgebra ℚ (Operator n) := .restrictScalars ℚ ℂ _
  exact Matrix.isStrictlyPositive_iff_posDef.mp ⟨ha.isSelfAdjoint.exp_nonneg,isUnit_exp _⟩

lemma tr_nonneg (ha : 0 ≤ A) : 0 ≤ tr A :=
  (Complex.nonneg_iff.mp ha.posSemidef.trace_nonneg).1

lemma tr_mono (h : A ≤ B) : tr A ≤ tr B := by
  rw [← sub_nonneg,← tr_sub]
  exact tr_nonneg (sub_nonneg.mpr h)

lemma tr_mul_nonneg (ha : 0 ≤ A) (hb : 0 ≤ B) : 0 ≤ tr (A*B) := by
  rw [tr_BX ha.posSemidef.isHermitian hb.posSemidef.isHermitian]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (ha.posSemidef.eigenvalues_nonneg i)
      (mul_nonneg (hb.posSemidef.eigenvalues_nonneg j) (Complex.normSq_nonneg _))

lemma traceExp_nonneg (ha : A.IsHermitian) : 0 ≤ traceExp A :=
  tr_nonneg ha.isSelfAdjoint.exp_nonneg

lemma traceExp_mono (ha : A.IsHermitian) (hab : A ≤ B) :
    traceExp A ≤ traceExp B := by
  have hb : B.IsHermitian := by
    simpa using (Matrix.le_iff.mp hab).isHermitian.add ha
  have h := trial_le hb (exp_positive ha)
  have h₀ := tr_mul_nonneg (sub_nonneg.mpr hab) ha.isSelfAdjoint.exp_nonneg
  rw [sub_mul,tr_sub] at h₀
  rw [← trial_eq ha]
  unfold trial at *
  linarith only [h,h₀]

lemma tilted_hermitian (ha : A.IsHermitian) (B : Operator n) : (A+CFC.log B).IsHermitian :=
  ha.add IsSelfAdjoint.log

lemma objective (A B X : Operator n) :
    trial (A+CFC.log B) X = tr (A*X) + tr X - entropy X B := by
  rw [trial,add_mul,tr_add,entropy]
  ring

theorem lieb (ha : A.IsHermitian) :
    ConcaveOn ℝ {B : Operator n | B.PosDef} (potential A) := by
  refine ⟨convex_positive,?_⟩
  intro B hb C hc a b ha' hb' he
  change B.PosDef at hb
  change C.PosDef at hc
  let X := exp (A+CFC.log B)
  let Y := exp (A+CFC.log C)
  have hX : X.PosDef := exp_positive (tilted_hermitian ha _)
  have hY : Y.PosDef := exp_positive (tilted_hermitian ha _)
  have hm : (a • X+b • Y).PosDef := convex_positive hX hY ha' hb' he
  have h := trial_le (tilted_hermitian ha (a • B + b • C)) hm
  have hd := joint_convex hb hX hc hY ha' hb' he
  have h₀ : trial (A+CFC.log B) X = potential A B := trial_eq (tilted_hermitian ha _)
  have h₁ : trial (A+CFC.log C) Y = potential A C := trial_eq (tilted_hermitian ha _)
  rw [← h₀,← h₁,smul_eq_mul,smul_eq_mul]
  refine le_trans ?_ h
  simp only [objective,mul_add,mul_smul_comm,tr_add,tr_smul]
  linarith only [hd]

lemma positive_of_one_le (h : 1 ≤ B) : B.PosDef := by
  simpa using (Matrix.PosDef.one.add_posSemidef (Matrix.le_iff.mp h))

theorem concave_above_one (ha : A.IsHermitian) :
    ConcaveOn ℝ (Ici (1 : Operator n)) (potential A) :=
  (lieb ha).subset (fun _ h => positive_of_one_le h) (convex_Ici _)

end Kpz.Profile.UniformColour.Certificate.Square.ProjectionSum
