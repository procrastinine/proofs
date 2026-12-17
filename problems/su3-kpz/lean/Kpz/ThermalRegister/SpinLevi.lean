import Kpz.ThermalRegister.SpinGradeTrace

/-!
# Reduction to Levi Casimirs

The zero grade is the Levi algebra. Its metric and its Killing form
give two quadratic operators on the register. The trace calculation
expresses the negative-grade test entirely in terms of these
operators, the register Casimir and the grading direction.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}

namespace Casimir

variable {e : Fin (Sec.k+1) → ℝ} {R : Gate α d}
  {J : Fin N → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} {c : ℝ}

variable [Nonempty α] [NeZero d] {B : Rep S.𝔤 (Fin N)}

variable {s : ℝ} {x : Fin N → ℝ} {H : Matrix α α ℂ} {p : One N}

def quadratic (A : Rep S.𝔤 α) (W : One N) :=
  ∑ a, ∑ b, W b a • (A.T a * A.T b)

def zeroMetric (B : Rep S.𝔤 (Fin N)) (x : Fin N → ℝ) := midGrade (B.act x)

def zeroKilling (B : Rep S.𝔤 (Fin N)) (x : Fin N → ℝ) : One N :=
  let P := zeroMetric B x
  Matrix.of fun b a => trace (P*B.T a*P*B.T b)

lemma quadratic_identity (A : Rep S.𝔤 α) :
    quadratic A 1 = ((N*A.cT:ℝ):ℂ) • 1 := by
  simp only [quadratic,Matrix.one_apply,ite_smul,one_smul,zero_smul,
    sum_ite_eq',mem_univ,ite_true,generator_casimir]

lemma quadratic_grade (hb : IsAdjoint B) (A : Rep S.𝔤 α) (x : Fin N → ℝ) :
    quadratic A (B.act x) = (-((S.𝔤.Cadj:ℂ)/2)) • A.act x := by
  have he (a : Fin N) :
      ∑ b, (B.act x) b a • A.T b = adM (A.act x) (A.T a) := by
    have ha : A.lc (axis a) = A.T a := by unfold axis; rw [A.lc_single,one_smul]
    have ht := A.comm_act_lc x (axis a)
    rw [ha,← adjoint_act hb x,A.lc_apply] at ht
    simp only [axis_mul] at ht
    exact ht.symm
  have hs (a : Fin N) :
      ∑ b, (B.act x) b a • (A.T a * A.T b) =
        A.T a * A.act x * A.T a - A.T a * A.T a * A.act x := by
    have ht := congrArg (fun M => A.T a * M) (he a)
    simpa only [Finset.mul_sum,mul_smul_comm,ad_apply,mul_sub,← Matrix.mul_assoc] using ht
  rw [quadratic]
  simp_rw [hs]
  rw [sum_sub_distrib,← Finset.sum_mul,generator_casimir,smul_mul_assoc,Matrix.one_mul,
    quadratic_sum A _ (A.cas_act x),Complex.ofReal_sub,Complex.ofReal_div,
    Complex.ofReal_ofNat]
  module

lemma trace_coefficient (hb : IsAdjoint B) (hw : B.act x*B.act x*B.act x=B.act x)
    (a b : Fin N) :
    trace (B.T a*B.T b*negGrade (B.act x)) =
      (S.𝔤.Cadj:ℂ)/4 * (1:One N) b a + (S.𝔤.Cadj:ℂ)/4 * zeroMetric B x b a -
      (1/2:ℂ)*zeroKilling B x b a - (S.𝔤.Cadj:ℂ)/4 * B.act x b a := by
  rw [grade_trace_abstract (grade_transpose hb x) (adjoint_transpose hb a)
    (adjoint_transpose hb b) hw (cubic_commutator hb hw a),trace_axis hb,
    negative_double hb,negative_comm hb]
  simp only [zeroKilling,Matrix.of_apply,zeroMetric,midGrade,Matrix.sub_apply,Matrix.one_apply]
  by_cases h : a=b
  · rw [ite_eq_left h,ite_eq_left h.symm]
    ring
  rw [ite_eq_right h,ite_eq_right (Ne.symm h)]
  ring

lemma negative_quadratic (hb : IsAdjoint B) (A : Rep S.𝔤 α)
    (hw : B.act x*B.act x*B.act x=B.act x) :
    sliceQuadratic A B (negGrade (B.act x)) =
      ((S.𝔤.Cadj:ℂ)/4) • quadratic A 1 +
      ((S.𝔤.Cadj:ℂ)/4) • quadratic A (zeroMetric B x) -
      (1/2:ℂ) • quadratic A (zeroKilling B x) -
      ((S.𝔤.Cadj:ℂ)/4) • quadratic A (B.act x) := by
  simp only [sliceQuadratic,trace_coefficient hb hw,quadratic,sub_smul,add_smul,mul_smul,
    Finset.smul_sum,sum_add_distrib,sum_sub_distrib]

lemma negative_spin (hb : IsAdjoint B) (A : Rep S.𝔤 α) (x : Fin N → ℝ) :
    sliceLinear A B (negGrade (B.act x)) = (-((S.𝔤.Cadj:ℂ)/2)) • A.act x := by
  simp only [sliceLinear,negative_linear hb]
  simp only [Rep.act,Finset.smul_sum,mul_smul]

theorem slice_levi (hb : IsAdjoint B) (A : Rep S.𝔤 α)
    (hw : B.act x*B.act x*B.act x=B.act x) (s : ℝ) :
    slice A B (negGrade (B.act x)) s =
      ((S.𝔤.Cadj/4:ℝ):ℂ) • (((N*A.cT:ℝ):ℂ) • 1 + quadratic A (zeroMetric B x)) -
      ((1/2:ℝ):ℂ) • quadratic A (zeroKilling B x) +
      ((S.𝔤.Cadj^2/8-s*S.𝔤.Cadj/2:ℝ):ℂ) • A.act x := by
  rw [slice,negative_spin hb,negative_quadratic hb A hw,quadratic_identity,quadratic_grade hb]
  push_cast
  module

end Casimir

end Kpz.ThermalRegister
