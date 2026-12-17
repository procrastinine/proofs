import Kpz.ThermalRegister.LeviCartan

/-!
# Evaluation of the two restricted forms

The grade-zero projection keeps all Cartan elements. Its two
appearances in the trace for the Killing form select precisely the
root pairs of grade zero.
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

variable [Nonempty J]

lemma metric_cartan (D : RootFrame U ρ) (hw : FullRank U.rootWeight)
    (hx : A.act x = U.linearH ω) (hb : IsAdjoint B) (u v : L → ℝ) :
    cVec U v ⬝ᵥ zeroMetric B x *ᵥ cVec U u = ((u ⬝ᵥ v:ℝ):ℂ) := by
  have hu := direction_act U D.positive.ne' u
  have hv := direction_act U D.positive.ne' v
  rw [levi_metric_fix (compact_cartan D.positive.ne' hx hb u),
    dotProduct_comm,cVec,cVec,coords_linearH D.positive.ne' hu,
    coords_linearH D.positive.ne' hv,← direction_pair D hw hu hv]
  simp only [dotProduct,Complex.ofReal_sum,Complex.ofReal_mul]

lemma metric_eVec (hA : A.cT ≠ 0) (hx : A.act x = U.linearH ω)
    (hc : ∀ j, ω ⬝ᵥ U.rootWeight j = 0 ∨ ω ⬝ᵥ U.rootWeight j = 1)
    (hb : IsAdjoint B) (j : J) :
    zeroMetric B x *ᵥ eVec U j = if ω ⬝ᵥ U.rootWeight j = 0 then eVec U j else 0 := by
  rcases hc j with hj | hj <;>
    simp [zeroMetric,midGrade,sub_mulVec,adjoint_act hb,← mulVec_mulVec,ad_eVec hA hx,hj]

lemma metric_fVec (hA : A.cT ≠ 0) (hx : A.act x = U.linearH ω)
    (hc : ∀ j, ω ⬝ᵥ U.rootWeight j = 0 ∨ ω ⬝ᵥ U.rootWeight j = 1)
    (hb : IsAdjoint B) (j : J) :
    zeroMetric B x *ᵥ fVec U j = if ω ⬝ᵥ U.rootWeight j = 0 then fVec U j else 0 := by
  rcases hc j with hj | hj <;>
    simp [zeroMetric,midGrade,sub_mulVec,adjoint_act hb,← mulVec_mulVec,ad_fVec hA hx,hj,
      mulVec_neg]

lemma killing_cartan (D : RootFrame U ρ) (hx : A.act x = U.linearH ω)
    (hc : ∀ j, ω ⬝ᵥ U.rootWeight j = 0 ∨ ω ⬝ᵥ U.rootWeight j = 1)
    (hb : IsAdjoint B) (u v : L → ℝ) :
    cVec U v ⬝ᵥ zeroKilling B x *ᵥ cVec U u =
      (leviKilling (gradeRoots U.rootWeight ω 0) u v:ℂ) := by
  have hu := direction_act U D.positive.ne' u
  have hv := direction_act U D.positive.ne' v
  rw [levi_killing_pair,cVec_act D.positive.ne' hb,cVec_act D.positive.ne' hb]
  let f := fun j => ((U.rootWeight j ⬝ᵥ u)*(U.rootWeight j ⬝ᵥ v):ℝ)
  change _ = ((2 * ∑ j : GradeIndex U.rootWeight ω 0, f j:ℝ):ℂ)
  rw [sum_grade,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_sum]
  apply trace_root_values D
  · intro a
    simp only [← mulVec_mulVec,ad_hVec D.positive.ne' hv,mulVec_zero]
  · intro j
    simp only [← mulVec_mulVec,ad_eVec D.positive.ne' hv,
      mulVec_smul,metric_eVec D.positive.ne' hx hc hb]
    split
    · rw [ad_eVec D.positive.ne' hu,mulVec_smul,metric_eVec D.positive.ne' hx hc hb,
        ite_eq_left (by assumption),smul_smul,show f j =
        (u ⬝ᵥ U.rootWeight j)*(v ⬝ᵥ U.rootWeight j) by
          rw [dotProduct_comm u,dotProduct_comm v],Complex.ofReal_mul,mul_comm]
    simp
  intro j
  simp only [← mulVec_mulVec,ad_fVec D.positive.ne' hv,mulVec_smul,
    metric_fVec D.positive.ne' hx hc hb]
  split
  · rw [ad_fVec D.positive.ne' hu,mulVec_smul,metric_fVec D.positive.ne' hx hc hb,
      ite_eq_left (by assumption),smul_smul,neg_mul_neg,show f j =
      (u ⬝ᵥ U.rootWeight j)*(v ⬝ᵥ U.rootWeight j) by
        rw [dotProduct_comm u,dotProduct_comm v],Complex.ofReal_mul,mul_comm]
  simp

end Kpz.ThermalRegister.Casimir
