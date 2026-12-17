import Kpz.ThermalRegister.RootKilling

/-!
# Invariant bilinear forms at grade zero

Both the restricted metric and the Levi Killing form vanish on
the nonzero grades and are invariant under all grade-zero generators.
This gives a common calculation of their Casimir operators.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalCurrent Kpz.CurrentBound
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister.Casimir

variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin n)} {S : Setting N d}
variable {L J : Type} [Fintype L] [Fintype J] {R : RootBasis V L J}
  {ρ ω η : L → ℝ} {x : Fin N → ℝ} {s : ℝ} {X : Matrix (Fin n) Unit ℂ}
variable [NeZero d] {B : Rep S.𝔤 (Fin N)} {A : Rep S.𝔤 (Fin n)}
  {U : RootBasis A L J} {M : One N} {v : Fin N → ℂ}

lemma adjoint_lc (hb : IsAdjoint B) (A : Rep S.𝔤 (Fin n))
    (u v : Fin N → ℂ) :
    A.lc (B.lc u *ᵥ v) = adM (A.lc u) (A.lc v) := by
  have ht (a : Fin N) : B.T a = adjointT S.𝔤 a :=
    Matrix.ext fun i j => (hb a i j).trans (adjointT_apply _ _ _ _).symm
  rw [B.lc_apply,A.lc_apply u]
  simp only [sum_mulVec,smul_mulVec,map_sum,map_smul,ht,adjointT_lc,
    ad_sum_left,ad_smul_left]

lemma adjoint_lc_transpose (hb : IsAdjoint B) (v : Fin N → ℂ) :
    (B.lc v)ᵀ = - B.lc v := by
  simp only [B.lc_apply,transpose_sum,transpose_smul,adjoint_transpose hb,smul_neg,
    sum_neg_distrib]

lemma skew_dot {K : One N} (hk : Kᵀ = -K) (u v : Fin N → ℂ) :
    (K *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ K *ᵥ v) := by
  rw [dotProduct_comm,← dotProduct_transpose_mulVec,hk,neg_mulVec,dotProduct_neg]

lemma dot_ext {u v : Fin N → ℂ}
    (h : ∀ a : Fin N → ℂ, a ⬝ᵥ u = a ⬝ᵥ v) : u=v := by
  funext i
  simpa [axis,dotProduct] using h (axis i)

lemma levi_comm (hb : IsAdjoint B) (hv : B.act x *ᵥ v = 0) :
    Commute (B.act x) (B.lc v) := by
  rw [adjoint_act hb] at hv
  exact sub_eq_zero.mp ((B.comm_act_lc _ _).trans (by rw [hv,map_zero]))

lemma levi_metric_comm (hb : IsAdjoint B) (hv : B.act x *ᵥ v = 0) :
    Commute (zeroMetric B x) (B.lc v) :=
  (Commute.one_left _).sub_left ((levi_comm hb hv).mul_left (levi_comm hb hv))

lemma levi_metric_fix {v : Fin N → ℂ} (hv : B.act x *ᵥ v = 0) :
    zeroMetric B x *ᵥ v = v := by
  rw [zeroMetric,midGrade,sub_mulVec,one_mulVec,← mulVec_mulVec,hv,mulVec_zero,sub_zero]

lemma levi_metric_right (hw : B.act x * B.act x * B.act x = B.act x) :
    zeroMetric B x * B.act x = 0 := by
  rw [zeroMetric,midGrade,sub_mul,Matrix.one_mul,hw,sub_self]

lemma levi_metric_left (hw : B.act x * B.act x * B.act x = B.act x) :
    B.act x * zeroMetric B x = 0 := by
  rw [zeroMetric,midGrade,mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hw,sub_self]

lemma levi_killing_pair (B : Rep S.𝔤 (Fin N)) (x : Fin N → ℝ) (u v : Fin N → ℂ) :
    v ⬝ᵥ zeroKilling B x *ᵥ u =
    trace (zeroMetric B x * B.lc u * zeroMetric B x * B.lc v) := by
  simp only [mulVec,dotProduct,zeroKilling,Matrix.of_apply,B.lc_apply,
    Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,
    Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma levi_killing_right (hb : IsAdjoint B)
    (hw : B.act x * B.act x * B.act x = B.act x) :
    zeroKilling B x * B.act x = 0 := by
  refine Matrix.ext_iff_mulVec.2 fun u => dot_ext fun v => ?_
  rw [← mulVec_mulVec,levi_killing_pair,zero_mulVec,dotProduct_zero]
  have he : B.lc (B.act x *ᵥ u) = adM (B.act x) (B.lc u) := by
    rw [ad_apply,B.comm_act_lc,adjoint_act hb]
  rw [he,ad_apply,mul_sub,← Matrix.mul_assoc,levi_metric_right hw,Matrix.zero_mul,
    zero_sub,Matrix.neg_mul,Matrix.mul_assoc,Matrix.mul_assoc,levi_metric_left hw,
    Matrix.mul_zero,Matrix.mul_zero,neg_zero,Matrix.zero_mul,Matrix.trace_zero]

/-- The two properties needed to form a Levi Casimir. -/
structure LeviForm (B : Rep S.𝔤 (Fin N)) (x : Fin N → ℝ) (M : One N) : Prop where
  supported : M * B.act x = 0
  equivariant : ∀ v, B.act x *ᵥ v = 0 → Commute M (B.lc v)

lemma metric_form (hb : IsAdjoint B) (hw : B.act x * B.act x * B.act x = B.act x) :
    LeviForm B x (zeroMetric B x) :=
  ⟨levi_metric_right hw,fun _ hv => levi_metric_comm hb hv⟩


lemma killing_form (hb : IsAdjoint B) (hw : B.act x * B.act x * B.act x = B.act x) :
    LeviForm B x (zeroKilling B x) := by
  refine ⟨levi_killing_right hb hw,fun u hu => ?_⟩
  refine Matrix.ext_iff_mulVec.2 fun w => dot_ext fun v => ?_
  have he : v ⬝ᵥ B.lc u *ᵥ (zeroKilling B x *ᵥ w) =
      -((B.lc u *ᵥ v) ⬝ᵥ (zeroKilling B x *ᵥ w)) := by
    rw [skew_dot (adjoint_lc_transpose hb _),neg_neg]
  have hc := ad_eq_zero (levi_metric_comm hb hu).symm.eq
  rw [← mulVec_mulVec,← mulVec_mulVec,he,levi_killing_pair,levi_killing_pair,
    adjoint_lc hb,adjoint_lc hb,trace_ad,neg_neg,ad_mul,ad_mul,hc,
    Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero]

end Kpz.ThermalRegister.Casimir
