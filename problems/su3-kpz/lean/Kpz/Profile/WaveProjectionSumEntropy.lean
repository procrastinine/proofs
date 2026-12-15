module

public import Kpz.Profile.WaveProjectionSumBasis

/-!
# Relative entropy in two eigenbases

The squared overlaps of two orthonormal eigenbases give the weights
in an elementary scalar formula for relative entropy. The same
weights prove the trace-exponential variational inequality.
-/

@[expose] public section

noncomputable section

open Matrix NormedSpace
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.ProjectionSum

variable {n : ℕ}

variable {B X : Operator n} (hb : B.IsHermitian) (hx : X.IsHermitian)

def overlapWeight (hb : B.IsHermitian) (hx : X.IsHermitian) (i j : Fin n) :=
  Complex.normSq (coord hb hx 1 i j)

def entropy (X B : Operator n) :=
  tr (X * CFC.log X) - tr (CFC.log B * X)

def trial (A X : Operator n) :=
  tr (A * X) + tr X - tr (X * CFC.log X)

def traceExp (A : Operator n) := tr (exp A)

lemma tr_exp :
    traceExp B = ∑ i, ∑ j, Real.exp (hb.eigenvalues i) * overlapWeight hb hx i j := by
  rw [traceExp,← CFC.real_exp_eq_normedSpace_exp hb.isSelfAdjoint,
    ← mul_one (cfc Real.exp B),tr_sum hb hx]
  simp only [coord_left,mul_comm (↑(Real.exp _) : ℂ),dot_mul,dot_self,overlapWeight]

lemma tr_X :
    tr X = ∑ i, ∑ j, hx.eigenvalues j * overlapWeight hb hx i j := by
  rw [tr_sum hb hx]
  simp only [overlap,dot_mul,dot_self,overlapWeight]

lemma tr_BX :
    tr (B * X) =
      ∑ i, ∑ j, hb.eigenvalues i * (hx.eigenvalues j * overlapWeight hb hx i j) := by
  rw [tr_sum hb hx]
  simp only [coord_B,overlap,mul_comm (↑(hb.eigenvalues _) : ℂ),dot_mul,dot_self,overlapWeight]

lemma tr_log_BX :
    tr (CFC.log B * X) =
      ∑ i, ∑ j, Real.log (hb.eigenvalues i) * (hx.eigenvalues j * overlapWeight hb hx i j) := by
  rw [CFC.log,tr_sum hb hx]
  simp only [coord_left,overlap,mul_comm (↑(Real.log _) : ℂ),dot_mul,dot_self,overlapWeight]

lemma tr_X_log :
    tr (X * CFC.log X) =
      ∑ i, ∑ j, Real.log (hx.eigenvalues j) * (hx.eigenvalues j * overlapWeight hb hx i j) := by
  rw [CFC.log,tr_sum hb hx]
  simp only [coord_right,overlap,dot_mul,dot_self,overlapWeight]

lemma entropy_eq :
    entropy X B = ∑ i, ∑ j, overlapWeight hb hx i j *
      (hx.eigenvalues j * (Real.log (hx.eigenvalues j) - Real.log (hb.eigenvalues i))) := by
  rw [entropy,tr_X_log hb hx,tr_log_BX hb hx]
  simp only [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma exp_majorizes {x : ℝ} (hx : 0 < x) (a : ℝ) :
    a*x+x-Real.log x*x ≤ Real.exp a := by
  have h := Real.add_one_le_exp (a-Real.log x)
  rw [Real.exp_sub,Real.exp_log hx,le_div_iff₀ hx] at h
  linarith only [h]

include hb

theorem trial_le (hX : X.PosDef) : trial B X ≤ traceExp B := by
  have h := hX.isHermitian
  rw [trial,tr_BX hb h,tr_X hb h,tr_X_log hb h,tr_exp hb h]
  simp only [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have h₁ : 0 ≤ overlapWeight hb h i j := Complex.normSq_nonneg _
  have h₂ := exp_majorizes (hX.eigenvalues_pos j) (hb.eigenvalues i)
  linarith only [mul_le_mul_of_nonneg_right h₂ h₁]

theorem trial_eq : trial B (exp B) = traceExp B := by
  rw [trial,CFC.log_exp B hb.isSelfAdjoint,show tr (B * exp B) = tr (exp B * B) from
    congrArg Complex.re (trace_mul_comm _ _),add_sub_cancel_left,traceExp]

end Kpz.Profile.UniformColour.Certificate.Square.ProjectionSum
