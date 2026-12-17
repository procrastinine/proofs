import Kpz.ThermalPressure.Diagonal

/-!
# Logarithmic derivatives of finite spectral projectors along the real displacement
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.Operator ContDiff Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell Kpz.ThermalState.Fusion
variable {N k m : ℕ} [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    {A : Rep G α} {J I : Type} [Fintype J] [Fintype I]
    {P : PairSpectrum A V J} {C : Coordinates J I} {w : ℂ} {i : RowIndex k}

omit [NeZero d] [Nonempty α] in
theorem tangent_op (P : PairSpectrum A V J) (h : Phases C) (hw : Jet.Strip.inside w) :
    tangent (spectralGate P C) w = P.op (fun j => Complex.I * phaseSum C j w) := by
  have hz : RegularPoint w := Or.inr hw
  unfold spectralGate
  erw [tangent,(op_unit P (fun j => (h.regular hz j).1)).2,
    (op_deriv P (fun j => (h.regular hz j).2.differentiableAt)).deriv,P.op_mul]
  refine congrArg P.op (funext fun j => ?_)
  let f := fun u => rawComplex C u j
  have he : Complex.I * logDeriv f w = -phaseSum C j w := h.log hz j
  have ht := congrArg (fun x => -Complex.I * x) he
  rw [←mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul,neg_mul_neg] at ht
  erw [←ht,logDeriv_apply,div_eq_inv_mul]

omit [NeZero d] [Nonempty α] in
theorem jet_op (P : PairSpectrum A V J) (h : Phases C) (hw : Jet.Strip.inside w)
    (l : ℕ) :
    iteratedDeriv l (ThermalDefect.field (spectralGate P C) w) 0 =
      P.op (jetCoeff C w l) := by
  let r := fun j => displaced (phaseSum C j) w
  have hg (j : J) : ContDiffAt ℝ l (r j) 0 :=
    ((shift_smooth (fun _ => phaseSum_analytic h j) hw).of_le (WithTop.coe_le_coe.mpr
      (show (l:ℕ∞) ≤ ⊤ from le_top))).contDiffAt
  have ha (j : J) : ContDiffAt ℝ l (fun u => Complex.I * r j u) 0 :=
    contDiffAt_const.mul (hg j)
  have he : ThermalDefect.field (spectralGate P C) w =
      fun u => ∑ j, (Complex.I * r j u) • P.P j := by
    funext u
    rw [ThermalDefect.field,displaced,tangent_op P h (shift_inside hw u)]
    rfl
  rw [he,iteratedDeriv_fun_sum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [iteratedDeriv_smul_const (ha j),iteratedDeriv_const_mul _ (hg j)]
    unfold r
    rw [displaced_jet (phaseSum_analytic h j hw) l,jetCoeff,smul_eq_mul,mul_left_comm]
  · exact fun j _ => (ha j).smul contDiffAt_const

omit [NeZero d] [NeZero m] [Nonempty α] in
lemma field_eq (P : PairSpectrum A V J) (h : Phases C) (hw : Jet.Strip.inside w)
    (l : Fin m) : fieldJet m (spectralGate P C) w l =
      centred (P.op (jetCoeff C w l.val)) := by
  rw [fieldJet,centredJet,ThermalDefect.inputs,jet_op P h hw]

end Kpz.ThermalPressure
