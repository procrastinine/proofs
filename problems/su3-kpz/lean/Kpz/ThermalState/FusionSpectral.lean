import Kpz.ThermalState.FusionSmall
import Kpz.Yangian.Coordinates

/-!
# Normalized logarithmic derivatives of spectral sums
-/

noncomputable section

open Matrix Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.Operator Topology

namespace Kpz.ThermalState.Fusion

variable {J I : Type*} [Fintype J] [Fintype I]
variable {α γ : Type*} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
variable {N : ℕ} {G : LieAlg N} {A : Rep G α} {B : Rep G γ}


def traceDerivative (U : ℂ → Matrix α α ℂ) (z : ℂ) : ℂ :=
  Complex.I * ntr (Ring.inverse (U z) * deriv U z)

def rankWeight (P : PairSpectrum A B J) (j : J) : ℝ :=
  (P.P j).rank / (Fintype.card (α × γ) : ℝ)

variable (P : PairSpectrum A B J)

lemma ntr_projector (j : J) : ntr (P.P j) = (rankWeight P j:ℂ) := by
  have h : IsIdempotentElem (P.P j).toLin' := by
    rw [IsIdempotentElem,Module.End.mul_eq_comp,← Matrix.toLin'_mul,P.idem]
  rw [ntr,←Matrix.trace_toLin'_eq,
    ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr h).trace,rankWeight,Matrix.rank,
    Matrix.toLin'_apply']
  push_cast;ring

lemma rankWeight_pos [Nonempty α] [Nonempty γ] (j : J) : 0 < rankWeight P j := by
  have ht := re_ntr_conjTranspose_mul_self_pos (P.P j) (P.nonzero j)
  rwa [P.herm,P.idem,ntr_projector,Complex.ofReal_re] at ht

lemma op_trace (c : J → ℂ) :
    ntr (P.op c) = ∑ j, c j * (rankWeight P j:ℂ) := by
  simp only [←ntr_projector,ntr,PairSpectrum.op,Matrix.trace_sum,trace_smul,
    smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma weights_sum [Nonempty α] [Nonempty γ] : ∑ j, rankWeight P j = 1 := by
  have ht := op_trace P (fun _ => 1)
  rw [P.op_const,one_smul,ntr_one] at ht
  apply Complex.ofReal_injective
  simpa using ht.symm

lemma op_unit {c : J → ℂ} (hc : ∀ j, c j ≠ 0) :
    IsUnit (P.op c) ∧ Ring.inverse (P.op c) = P.op (fun j => (c j)⁻¹) := by
  have hr : P.op c * P.op (fun j => (c j)⁻¹) = 1 := by
    rw [P.op_mul,show (fun j => c j * (c j)⁻¹) = fun _ => 1 from
      funext fun j => mul_inv_cancel₀ (hc j),P.op_const,one_smul]
  have hu := IsUnit.of_mul_eq_one _ hr
  exact ⟨hu,by rw [←Matrix.mul_one (Ring.inverse _),←hr,←Matrix.mul_assoc,
    Ring.inverse_mul_cancel _ hu,Matrix.one_mul]⟩

lemma op_deriv {f : ℂ → J → ℂ} {z : ℂ}
    (hf : ∀ j, DifferentiableAt ℂ (fun w => f w j) z) :
    HasDerivAt (fun w => P.op (f w)) (P.op (fun j => deriv (fun w => f w j) z)) z := by
  apply HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun j w => f w j • P.P j) (A' := fun j => deriv (fun w => f w j) z • P.P j)
  exact fun j _ => (hf j).hasDerivAt.smul_const (P.P j)

theorem traceDerivative_op {f : ℂ → J → ℂ} {z : ℂ}
    (hu : ∀ j, f z j ≠ 0) (hf : ∀ j, DifferentiableAt ℂ (fun w => f w j) z) :
    traceDerivative (fun w => P.op (f w)) z =
      ∑ j, (rankWeight P j:ℂ) * (Complex.I * logDeriv (fun w => f w j) z) := by
  erw [traceDerivative,(op_unit P hu).2,(op_deriv P hf).deriv,P.op_mul,op_trace,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [logDeriv_apply];ring

end Kpz.ThermalState.Fusion
