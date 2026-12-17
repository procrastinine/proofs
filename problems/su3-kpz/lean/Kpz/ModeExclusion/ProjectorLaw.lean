import Kpz.Experiment.MeasurementMarginalState
import Kpz.LaxFamily.Basic
import Kpz.ModeExclusion.Moments

/-!
# Two projective measurements of possibly different observables

The first measurement resolves a Hermitian matrix A and the second
resolves B after time evolution by V. The initial state is the
normalized trace. Degeneracies are retained inside the outcome
projectors.
-/
noncomputable section
open Matrix Finset MeasureTheory Kpz.LaxFamily Kpz.ModeExclusion
open scoped ComplexOrder ENNReal ComplexConjugate

namespace Kpz.Experiment

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (V : Matrix ι ι ℂ)

/-- Lüders weight for observing x before V and y afterwards. -/
def outcomeWeight (x : outcomeValues hA) (y : outcomeValues hB) : ℝ :=
  let K := outcomeProj hB y * V * outcomeProj hA x
  (trace (K * traceDensity ι * Kᴴ)).re

lemma outcomeWeight_nonneg (x : outcomeValues hA) (y : outcomeValues hB) :
    0 ≤ outcomeWeight hA hB V x y :=
  (Complex.nonneg_iff.mp (traceDensity_pos.mul_mul_conjTranspose_same _).trace_nonneg).1

lemma outcomeWeight_eq (x : outcomeValues hA) (y : outcomeValues hB) :
    outcomeWeight hA hB V x y =
      (ntr (outcomeProj hA x * (Vᴴ * outcomeProj hB y * V))).re := by
  let P := outcomeProj hA x
  let Q := outcomeProj hB y
  have hp : Pᴴ = P := outcomeProj_herm _ _
  have hq : Qᴴ = Q := outcomeProj_herm _ _
  have hi : P*P = P := outcomeProj_idem _ _
  have hj : Q*Q = Q := outcomeProj_idem _ _
  have hc : (Q*V*P) * (Q*V*P)ᴴ = Q*V*P*Vᴴ*Q := by
    rw [conjTranspose_mul,conjTranspose_mul,hp,hq,← Matrix.mul_assoc,
      Matrix.mul_assoc (Q*V) P P,hi,← Matrix.mul_assoc]
  have he : ntr (Q*V*P*Vᴴ*Q) = ntr (P * (Vᴴ*Q*V)) := by
    rw [ntr_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,hj,
      Matrix.mul_assoc,ntr_mul_comm]
    simp only [Matrix.mul_assoc]
  change (trace ((Q*V*P)*traceDensity ι*(Q*V*P)ᴴ)).re =
    (ntr (P*(Vᴴ*Q*V))).re
  rw [traceDensity,Matrix.mul_smul,mul_one,Matrix.smul_mul,hc,← he,ntr,trace_smul,
    Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast]

lemma outcomeWeight_adjacent (x y : outcomeValues hA) :
    outcomeWeight hA hA V x y =
      adjacentWeight (fun r : outcomeValues hA => outcomeProj hA r) V x y := by
  let P := outcomeProj hA x
  let K := outcomeProj hA y * V
  change (trace (K*P*traceDensity ι*(K*P)ᴴ)).re =
    (trace (K*((Fintype.card ι:ℝ)⁻¹ • P)*Kᴴ)).re
  have h : P * Pᴴ = P := by simp only [P,outcomeProj_herm,outcomeProj_idem]
  rw [traceDensity,Matrix.mul_smul,mul_one,Matrix.smul_mul,conjTranspose_mul,
    ← Matrix.mul_assoc,Matrix.mul_assoc K P Pᴴ,h,Matrix.mul_smul,Matrix.smul_mul]

/-- The first coordinate is the initial outcome and the second the final outcome. -/
def outcomeLaw : Measure (ℝ × ℝ) :=
  ∑ p : (outcomeValues hA) × (outcomeValues hB),
    ENNReal.ofReal (outcomeWeight hA hB V p.1 p.2) •
      Measure.dirac ((p.1:ℝ),(p.2:ℝ))

omit [Nonempty ι] in
lemma outcomeLaw_integrable (f : ℝ × ℝ → ℝ) :
    Integrable f (outcomeLaw hA hB V) := by
  unfold outcomeLaw
  exact integrable_finsetSum_measure.mpr fun _ _ =>
    (integrable_dirac (by finiteness)).smul_measure (by finiteness)

lemma integral_outcomeLaw (f : ℝ × ℝ → ℝ) :
    (∫ x, f x ∂outcomeLaw hA hB V) =
      ∑ x : outcomeValues hA, ∑ y : outcomeValues hB, outcomeWeight hA hB V x y *
        f ((x:ℝ),(y:ℝ)) := by
  unfold outcomeLaw
  rw [integral_finsetSum_measure]
  · simp [Fintype.sum_prod_type,integral_dirac,ENNReal.toReal_ofReal (outcomeWeight_nonneg ..)]
  intro p _
  exact (integrable_dirac (by finiteness)).smul_measure (by finiteness)

end Kpz.Experiment
