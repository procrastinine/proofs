import Kpz.Profile.ScatterGaugeShift
import Kpz.Profile.ScatterGaugeInsert

/-!
# The elementary gauge rotation

Multiplying both eigenvalues by a common phase does not change the
rotation. Fixing the phase on the orthogonal complement gives an
especially simple logarithmic derivative.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Kpz.Profile.Gauge
open Scatter

variable {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]

lemma unit (a : RowLabel) (t : ℝ) (P : Plane d) :
    (phaseAction P (phase a t))ᴴ * phaseAction P (phase a t) = 1 := by
  have hp : P.valᴴ = P.val := P.property.isSelfAdjoint
  have he (z : ℂ) : (phaseAction P z)ᴴ = phaseAction P (conj z) := by
    rw [phaseAction,phaseAction,conjTranspose_add,conjTranspose_sub,conjTranspose_one,
      conjTranspose_smul,hp,Complex.star_def]
  rw [he,phaseAction_mul,phase_unit]
  simp [phaseAction]

def rotor (a : RowLabel) (t : ℝ) (P : Plane d) : unitaryGroup d ℂ :=
  ⟨phaseAction P (phase a t),Matrix.mem_unitaryGroup_iff'.mpr (unit a t P)⟩

def skew (a : RowLabel) (P : Plane d) := (Complex.I * (a.r : ℂ)) • P.val

lemma skew_star (a : RowLabel) (P : Plane d) : (skew a P)ᴴ = -skew a P := by
  have hp : P.valᴴ = P.val := P.property.isSelfAdjoint
  rw [skew,conjTranspose_smul,hp,Complex.star_def,map_mul,Complex.conj_I,Complex.conj_ofReal,
    neg_mul,neg_smul]

lemma rotor_continuous (a : RowLabel) :
    Continuous (Function.uncurry (rotor (d := d) a)) := by
  have hp : Continuous (fun p : ℝ × Plane d => p.2.val) := continuous_snd.subtype_val
  exact ((continuous_const.sub hp).add (((phase_continuous a).comp continuous_fst).smul
    hp)).subtype_mk _

lemma rotor_deriv (a : RowLabel) (t : ℝ) (P : Plane d) :
    HasDerivAt (fun s => (rotor a s P).val)
      ((rotor a t P).val * skew (moved a t) P) t := by
  have h := ((phase_deriv a t).smul_const P.val).const_add (1-P.val)
  change HasDerivAt (fun s => 1-P.val + phase a s • P.val)
    (phaseAction P (phase a t)*skew (moved a t) P) t
  rw [phaseAction,skew,Matrix.mul_smul,Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul,
    Matrix.smul_mul,P.property.isIdempotentElem.eq,sub_self,zero_add,smul_smul,mul_comm]
  exact h

lemma conjugate_deriv {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [StarRing E]
    [StarModule ℝ E] [ContinuousStar E] {U : ℝ → E} {H : E} {t : ℝ}
    (h : HasDerivAt U (U t*H) t) (hs : star H = -H) (A : E) :
    HasDerivAt (fun s => star (U s) * A * U s)
      (turn (star (U t) * A * U t) H) t := by
  have he : HasDerivAt (fun s => star (U s)) (star H * star (U t)) t := by
    rw [← star_mul]
    exact h.star
  have hm := (he.mul_const A).mul h
  have e : turn (star (U t) * A * U t) H =
      star H * star (U t) * A * U t + star (U t) * A * (U t * H) := by
    rw [hs,turn]
    simp only [neg_mul,mul_assoc,neg_add_eq_sub]
  rw [e]
  exact hm

end Kpz.Profile.Gauge
