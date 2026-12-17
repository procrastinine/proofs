import Kpz.ThermalRegister.PositiveGrade
import Kpz.ThermalRegister.LeviBranch

/-!
# Raising operators of the three-step grading

Projecting each generator onto the positive grade gives a family
of raising operators. The sum of their squares in the Hermitian
metric is a difference of the full and Levi Casimirs, with a
linear Cartan correction.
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

variable {I J K L R : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype R]
  {Γ : LongRoots I L} {δ : J → L → ℝ} {β : K → L → ℝ}
  {ω ρ ρ₀ : L → ℝ} {W : Matrix α α ℂ} {k : ℝ}

def part (A : Rep S.𝔤 α) (M : One N) (a : Fin N) := A.lc (M *ᵥ axis a)

def up (A : Rep S.𝔤 α) (B : Rep S.𝔤 (Fin N)) (x : Fin N → ℝ) :=
  part A (posGrade (B.act x))

def neutral (A : Rep S.𝔤 α) (B : Rep S.𝔤 (Fin N)) (x : Fin N → ℝ) :=
  part A (zeroMetric B x)

lemma part_apply (A : Rep S.𝔤 α) (M : One N) (a : Fin N) :
    part A M a = ∑ b, M b a • A.T b := by
  simp only [part,Rep.lc_apply,axis_mul]

lemma sum_parts (hb : IsAdjoint B) (A : Rep S.𝔤 α) (x : Fin N → ℝ) (a : Fin N) :
    up A B x a + neutral A B x a + (up A B x a)ᴴ = A.T a := by
  have hh : star (posGrade (B.act x) *ᵥ axis a) = negGrade (B.act x) *ᵥ axis a := by
    ext b
    rw [Pi.star_apply,axis_mul,axis_mul,← conjTranspose_apply,
      posGrade_herm (B.act_herm x),← transpose_apply (posGrade (B.act x)),posGrade_formula,transpose_smul,
      transpose_add,transpose_mul,grade_transpose hb,neg_mul_neg,← sub_eq_add_neg,negGrade]
  have he : posGrade (B.act x) + zeroMetric B x + negGrade (B.act x) = 1 := by
    rw [posGrade_formula,zeroMetric,midGrade,negGrade]
    module
  rw [up,neutral,part,part,Rep.lc_conjTranspose,hh,← map_add,← map_add,
    ← add_mulVec,← add_mulVec,he,one_mulVec]
  unfold axis
  rw [A.lc_single,one_smul]

lemma quadratic_parts (A : Rep S.𝔤 α) {M : One N} (hh : Mᴴ=M) (hi : M*M=M) :
    ∑ a, (part A M a)ᴴ * part A M a = quadratic A M := by
  have he (a b c : Fin N) : M c a * star (M b a) = M c a * M a b := by
    rw [← conjTranspose_apply,hh]
  simp only [part_apply,conjTranspose_sum,conjTranspose_smul,A.herm,quadratic]
  simp only [Finset.sum_mul]
  simp only [smul_mul_assoc,Finset.mul_sum,mul_smul_comm,smul_smul,he]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_smul,← Matrix.mul_apply,hi]

lemma quadratic_raising (hb : IsAdjoint B) (A : Rep S.𝔤 α)
    (hw : B.act x*B.act x*B.act x=B.act x) :
    (2:ℂ) • ∑ a, (up A B x a)ᴴ * up A B x a =
      ((N*A.cT:ℝ):ℂ) • 1 - quadratic A (zeroMetric B x) -
        ((S.𝔤.Cadj/2:ℝ):ℂ) • A.act x := by
  rw [up,quadratic_parts A (posGrade_herm (B.act_herm _)) (posGrade_idem hw),
    ← quadratic_identity,show ((S.𝔤.Cadj/2:ℝ):ℂ) • A.act x =
      -quadratic A (B.act x) by rw [quadratic_grade hb,neg_smul,neg_neg]; push_cast; rfl]
  rw [sub_neg_eq_add]
  simp only [quadratic,Finset.smul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [posGrade_formula,zeroMetric,midGrade,Matrix.smul_apply,Matrix.add_apply,
    Matrix.sub_apply,smul_eq_mul]
  module

lemma quadratic_neutral (A : Rep S.𝔤 α) (hw : B.act x*B.act x*B.act x=B.act x) :
    ∑ a, (neutral A B x a)ᴴ * neutral A B x a = quadratic A (zeroMetric B x) := by
  apply quadratic_parts
  · simp [zeroMetric,midGrade,B.act_herm]
  rw [zeroMetric,midGrade,sub_mul,Matrix.one_mul,mul_sub,Matrix.mul_one,
    ← Matrix.mul_assoc,hw,sub_self,sub_zero]

lemma up_raises (hb : IsAdjoint B) (A : Rep S.𝔤 α)
    (hw : B.act x*B.act x*B.act x=B.act x) (a : Fin N) :
    adM (A.act x) (up A B x a) = up A B x a := by
  rw [ad_apply,up,part,A.comm_act_lc,← adjoint_act hb,mulVec_mulVec,posGrade_eigen hw]

lemma up_degree (hb : IsAdjoint B) (hw : B.act x*B.act x*B.act x=B.act x)
    (hW : degree A s x * W = (k:ℂ) • W) (a : Fin N) :
    degree A s x * (up A B x a * W) = ((k-1:ℝ):ℂ) • (up A B x a * W) := by
  have ht : degree A s x * up A B x a = up A B x a * degree A s x - up A B x a := by
    have he := up_raises hb A hw a
    rw [ad_apply,sub_eq_iff_eq_add] at he
    rw [degree,sub_mul,mul_sub,he,smul_mul_assoc,mul_smul_comm,Matrix.one_mul,Matrix.mul_one]
    abel
  rw [← Matrix.mul_assoc,ht,sub_mul,Matrix.mul_assoc,hW,mul_smul_comm,
    Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]

end Casimir

end Kpz.ThermalRegister
