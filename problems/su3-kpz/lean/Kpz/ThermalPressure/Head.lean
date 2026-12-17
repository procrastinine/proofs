import Kpz.ThermalPressure.Field

/-!
# The common-denominator term is exactly the physical spin contraction
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell Kpz.ThermalState.Fusion
variable {N k m : ℕ} [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    {A : Rep G α} {J I : Type} [Fintype J] [Fintype I]
    {P : PairSpectrum A V J} {C : Coordinates J I} {w : ℂ} {i : RowIndex k}

omit [NeZero d] [Nonempty α] in
lemma trace_pairX (A : Rep G α) (V : Rep G (Fin d)) :
    ntr (pairX A V) = 0 := by
  simp only [ntr,pairX,Matrix.trace_sum,trace_kronecker,A.trace_T,zero_mul,
    Finset.sum_const_zero,mul_zero]

omit [NeZero d] [Nonempty α] in
lemma principal_pair (i : RowIndex k) (w : ℂ)
    (A : Rep G α) (V : Rep G (Fin d)) :
    principal i w A.T (colour V) = (quadratic i w)⁻¹ • (-Complex.I • pairX A V) := by
  simp only [principal,coupled,colour,pairX,kronecker_smul,Finset.smul_sum]

omit [NeZero d] [Nonempty α] in
lemma chief_zero (h : C.Matches P) (i : RowIndex k) (w : ℂ) :
    P.op (chiefCoeff C i w 0) =
      principal i w A.T (colour V) + (Complex.I * (offsetValue C : ℂ) / quadratic i w) • 1 := by
  rw [principal_pair,←P.coupling_op,←P.op_const]
  simp only [PairSpectrum.op,Finset.smul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_smul,←add_smul,chiefCoeff,ite_true,h.spectral,Complex.ofReal_sub]
  exact congrArg (· • P.P j) (by ring)

lemma head_eq (h : C.Matches P) (i : RowIndex k) (w : ℂ) (j : Fin m) :
    headJet m i w A.T V j = centred (P.op (chiefCoeff C i w j.val)) := by
  by_cases hj : j=0
  · subst j
    rw [headJet,atEntrance,Pi.single_eq_same,Fin.val_zero,chief_zero h,centre_plus,
      principal_pair,centred,ntr_smul,ntr_smul,trace_pairX,mul_zero,mul_zero,zero_smul,sub_zero]
  · have hs : j.val ≠ 0 := fun he => hj (Fin.ext he)
    rw [headJet,atEntrance,Pi.single_eq_of_ne hj,
      show chiefCoeff C i w j.val = fun _ => 0 from funext fun _ => ite_eq_right hs,
      P.op_const,zero_smul,centred,ntr,trace_zero,mul_zero,zero_smul,sub_zero]

end Kpz.ThermalPressure
