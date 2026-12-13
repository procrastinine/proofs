import Kpz.Profile.CoherentOrbit
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Measure.Support

/-!
# Analytic rotations of a complex subspace
-/

noncomputable section

open Matrix MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator Topology

namespace Kpz.Profile.Scatter

variable {d : Type} [Fintype d] [DecidableEq d]


open Complex selfAdjoint Unitary

/-- The argument is continuous on a finite spectrum, even at a point
where the usual argument has a branch cut. -/
lemma unitary_log {A : Type} [CStarAlgebra A] (u : unitary A)
    (h : (spectrum ℂ u.val).Finite) :
    expUnitary (argSelfAdjoint u) = u := by
  apply Subtype.ext
  rw [expUnitary_coe, argSelfAdjoint_coe, ← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ),
    ← cfc_comp_smul .., ← cfc_comp' (hg := (h.image _).continuousOn _) (hf := h.continuousOn _)]
  conv_rhs => rw [← cfc_id' ℂ u.val]
  congr! 1 with y hy
  have hy₁ : ‖y‖ = 1 := spectrum.norm_eq_one_of_unitary u.2 hy
  have h : I * y.arg = log y :=
    Complex.ext (by simp [log_re,hy₁]) (by simp [log_im])
  simpa [← exp_eq_exp_ℂ,h] using exp_log (norm_ne_zero_iff.mp (hy₁.trans_ne one_ne_zero))

lemma rotation_log (u : unitaryGroup d ℂ) : expUnitary (argSelfAdjoint u) = u :=
  unitary_log u u.val.finite_spectrum

def rotationPath (u : unitaryGroup d ℂ) (t : ℝ) : unitaryGroup d ℂ :=
  expUnitary (t • argSelfAdjoint u)

@[simp] lemma rotationPath_zero (u : unitaryGroup d ℂ) : rotationPath u 0 = 1 := by
  simp [rotationPath]

@[simp] lemma rotationPath_one (u : unitaryGroup d ℂ) : rotationPath u 1 = u := by
  simp [rotationPath,rotation_log]

lemma rotationPath_analytic (u : unitaryGroup d ℂ) (t : ℝ) :
    AnalyticAt ℝ (fun r => (rotationPath u r).val) t := by
  let M := I • (argSelfAdjoint u).val
  have he : (fun r => (rotationPath u r).val) = fun r : ℝ => NormedSpace.exp (r • M) := by
    funext r
    rw [rotationPath,expUnitary_coe]
    exact congrArg NormedSpace.exp (smul_comm _ r _)
  rw [he]
  have h : AnalyticAt ℝ (fun r : ℝ => r • M) t := analyticAt_id.smul analyticAt_const
  exact (NormedSpace.exp_analytic (𝕂:=ℝ) (t • M)).comp (f := fun r : ℝ => r • M) h

lemma det_analytic {F : ℝ → Matrix d d ℂ} {t : ℝ} (h : AnalyticAt ℝ F t) :
    AnalyticAt ℝ (fun x => (F x).det) t := by
  simp_rw [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  refine analyticAt_const.mul ?_
  refine Finset.analyticAt_fun_prod _ (fun i _ => ?_)
  exact ((Matrix.entryLinearMap ℝ ℂ (σ i) i).toContinuousLinearMap.analyticAt _).comp h

variable [Nonempty d]

lemma rotation_analytic (U : unitaryGroup d ℂ) (P : Plane d) (t : ℝ) :
    AnalyticAt ℝ (fun x => (rotatePlane (rotationPath U x) P).val) t := by
  let a := fun x => (rotationPath U x).val
  have h := rotationPath_analytic U t
  have hstar : AnalyticAt ℝ (fun x => star (a x)) t :=
    ((starL ℝ : Matrix d d ℂ ≃L[ℝ] Matrix d d ℂ).toContinuousLinearMap.analyticAt _).comp h
  exact (h.mul (analyticAt_const (v:=P.val))).mul hstar

end Kpz.Profile.Scatter
