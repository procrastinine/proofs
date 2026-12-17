import Kpz.ThermalRegister.SpinGrading

/-!
# Traces of one and two generators on the negative grade

Transposition interchanges the outer grades. The cubic equation
eliminates any transition directly between them. A trace on one
outer grade then splits into the full Killing form, the grade-zero
Killing form, and the commutator contribution.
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

lemma trace_rot (X Y Z : One N) : trace (X*Y*Z) = trace (Y*Z*X) := by
  rw [Matrix.mul_assoc,Matrix.trace_mul_comm]

lemma symmetric_trace {W M : One N} (hw : Wᵀ = -W) (hm : Mᵀ = -M) :
    trace (M * (W*W)) = 0 := by
  have he := Matrix.trace_transpose (M * (W*W))
  simp only [transpose_mul,hw,hm,neg_mul,Matrix.mul_neg,neg_neg,trace_neg] at he
  rw [Matrix.trace_mul_comm] at he
  exact neg_eq_self.mp he

lemma reverse_three {W M D : One N} (hw : Wᵀ = -W) (hm : Mᵀ = -M) (hd : Dᵀ = -D) :
    trace (M*D*W) = -trace (D*M*W) := by
  conv_lhs => rw [← Matrix.trace_transpose]
  simp only [transpose_mul,hw,hm,hd,neg_mul,Matrix.mul_neg,neg_neg,trace_neg]
  rw [Matrix.trace_mul_comm]

lemma reverse_four {W M D : One N} (hw : Wᵀ = -W) (hm : Mᵀ = -M) (hd : Dᵀ = -D) :
    trace (W*W*M*D) = trace (M*(W*W)*D) := by
  conv_lhs => rw [← Matrix.trace_transpose]
  rw [transpose_mul,transpose_mul,transpose_mul,hw,hm,hd]
  simp only [neg_mul,Matrix.mul_neg,neg_neg]
  rw [Matrix.trace_mul_comm]

lemma middle_trace {W M D : One N} (hw : Wᵀ = -W) (hm : Mᵀ = -M) (hd : Dᵀ = -D)
    (he : W*W*W=W) (hc : adM W (adM W (adM W M)) = adM W M) :
    trace (M*D*midGrade W) = trace (midGrade W*M*midGrade W*D) +
      trace (adM W (adM W M)*D)/2 := by
  have hl : adM W (adM W M) = W*W*M + M*(W*W) - (W*M*W + W*M*W) := by
    rw [ad_apply,ad_apply]
    noncomm_ring
  rw [hl,cubic_sandwich he hc,Matrix.trace_mul_comm _ (midGrade W),
    ← Matrix.mul_assoc,midGrade]
  simp only [sub_mul,mul_sub,Matrix.one_mul,Matrix.mul_one,add_mul,
    trace_add,trace_sub,reverse_four hw hm hd]
  ring

lemma grade_trace_abstract {W M D : One N} (hw : Wᵀ = -W) (hm : Mᵀ = -M) (hd : Dᵀ = -D)
    (he : W*W*W=W) (hc : adM W (adM W (adM W M)) = adM W M) :
    trace (M*D*negGrade W) =
      (trace (M*D) - trace (midGrade W*M*midGrade W*D))/2 -
        trace (adM W (adM W M)*D)/4 - trace (adM M D*W)/4 := by
  have ht := middle_trace hw hm hd he hc
  rw [show trace (M*D*midGrade W) = trace (M*D)-trace (M*D*(W*W)) by
    rw [midGrade,mul_sub,Matrix.mul_one,trace_sub]] at ht
  rw [ad_apply M D,sub_mul,trace_sub,negGrade,mul_smul_comm,mul_sub,trace_smul,
    trace_sub,smul_eq_mul,reverse_three hw hd hm]
  linear_combination -ht/2

lemma negative_linear (hb : IsAdjoint B) (x : Fin N → ℝ) (a : Fin N) :
    trace (B.T a * negGrade (B.act x)) = -((S.𝔤.Cadj:ℂ)/2)*x a := by
  rw [negGrade,mul_smul_comm,mul_sub,trace_smul,trace_sub,smul_eq_mul,
    symmetric_trace (grade_transpose hb _) (adjoint_transpose hb _),B.act_eq_lc,trace_gen hb]
  ring

lemma negative_double (hb : IsAdjoint B) (x : Fin N → ℝ) (a b : Fin N) :
    trace (adM (B.act x) (adM (B.act x) (B.T a))*B.T b) =
      (S.𝔤.Cadj:ℂ)*(B.act x*B.act x) b a := by
  rw [Matrix.trace_mul_comm,double_grade hb,trace_gen hb,axis_mul]

lemma negative_comm (hb : IsAdjoint B) (x : Fin N → ℝ) (a b : Fin N) :
    trace (adM (B.T a) (B.T b)*B.act x) =
      (S.𝔤.Cadj:ℂ)*(B.act x) b a := by
  rw [ad_apply,sub_mul,trace_sub,trace_rot (B.T a)]
  have he : trace (B.T b * adM (B.act x) (B.T a)) =
      (S.𝔤.Cadj:ℂ)*(B.act x) b a := by
    rw [← axis_lc B a,ad_apply,B.comm_act_lc,← adjoint_act hb,trace_gen hb,axis_mul]
  rw [← he,ad_apply,mul_sub,trace_sub]
  simp only [← Matrix.mul_assoc]

end Casimir

end Kpz.ThermalRegister
