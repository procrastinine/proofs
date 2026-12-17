import Kpz.ThermalRegister.LeviRoot
import Kpz.ThermalRegister.LeviTrace

/-!
# Levi Casimir eigenvalues on highest vectors

For every grade-zero invariant form, the Cartan generators contribute
the pairing of the weight with itself. The root commutators contribute
the pairing with the sum of the positive Levi roots. In particular
this works for the degenerate Killing form of a reductive subalgebra.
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

lemma LeviForm.cartan_part (D : LeviForm B x M) (hb : IsAdjoint B)
    (hA : A.cT ≠ 0) (hx : A.act x = U.linearH ω)
    (hc : ∀ a, U.H a * X = (η a:ℂ) • X) :
    (∑ a, U.H a * A.lc (M *ᵥ hVec U a)) * X = A.lc (M *ᵥ cVec U η) * X := by
  classical
  rw [cVec_sum,mulVec_sum,map_sum,Matrix.sum_mul,Matrix.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  have he := D.cartan_zero hb hA hx (Pi.single a 1) a
  rw [cVec,U.linearH_single,ad_apply,sub_eq_zero] at he
  rw [hVec,he,Matrix.mul_assoc,hc,Matrix.mul_smul,mulVec_smul,map_smul,Matrix.smul_mul]

lemma cVec_total (U : RootBasis A L J) (ω : L → ℝ) :
    ∑ j : GradeIndex U.rootWeight ω 0, cVec U (U.rootWeight j) =
      (2:ℂ) • cVec U (gradeHalf U.rootWeight ω) := by
  have he : ∀ a, ∑ j : GradeIndex U.rootWeight ω 0, (U.rootWeight j a:ℂ) =
      (2:ℂ) * (gradeHalf U.rootWeight ω a:ℂ) := by
    intro a
    have h := congrFun (half_grade U.rootWeight ω) a
    simp only [gradeRoots,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
    exact_mod_cast h
  simp only [cVec_sum,Finset.smul_sum,smul_smul]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => by rw [← Finset.sum_smul,he]

variable [Nonempty J]

lemma LeviForm.root_part (D : LeviForm B x M) (hb : IsAdjoint B)
    (H : RootFrame U ρ) (hx : A.act x = U.linearH ω)
    (hc : ∀ j, ω ⬝ᵥ U.rootWeight j = 0 ∨ ω ⬝ᵥ U.rootWeight j = 1)
    (hr : ∀ j, U.values ω j = 0 → U.E j * X = 0) :
    (∑ j, (U.F j * A.lc (M *ᵥ eVec U j) + U.E j * A.lc (M *ᵥ fVec U j))) * X =
    (2:ℂ) • (A.lc (M *ᵥ cVec U (gradeHalf U.rootWeight ω)) * X) := by
  rw [Matrix.sum_mul]
  simp only [D.root_contribution hb H hx hc hr]
  rw [← sum_grade U.rootWeight ω 0 (fun j => A.lc (M *ᵥ cVec U (U.rootWeight j)) * X),
    ← Matrix.sum_mul,← map_sum,← mulVec_sum,cVec_total,mulVec_smul,map_smul,Matrix.smul_mul]

lemma LeviForm.eigen (D : LeviForm B x M) (hb : IsAdjoint B)
    (H : RootFrame U ρ) (hx : A.act x = U.linearH ω)
    (hc : ∀ j, ω ⬝ᵥ U.rootWeight j = 0 ∨ ω ⬝ᵥ U.rootWeight j = 1)
    (hr : ∀ j, U.values ω j = 0 → U.E j * X = 0)
    (ht : ∀ a, U.H a * X = (η a:ℂ) • X) :
    quadratic A M * X = ((cVec U η ⬝ᵥ M *ᵥ cVec U η) +
      2*(cVec U η ⬝ᵥ M *ᵥ cVec U (gradeHalf U.rootWeight ω))) • X := by
  rw [quadratic_roots U H.positive.ne',Matrix.add_mul,D.cartan_part hb H.positive.ne' hx ht,
    D.root_part hb H hx hc hr,D.apply_weight hb H.positive.ne' hx ht,
    D.apply_weight hb H.positive.ne' hx ht,smul_smul,add_smul]

lemma grade_polynomial (H : RootFrame U ρ) (hx : A.act x = U.linearH ω)
    (hc : ∀ j, ω ⬝ᵥ U.rootWeight j = 0 ∨ ω ⬝ᵥ U.rootWeight j = 1)
    (hb : IsAdjoint B) :
    B.act x * B.act x * B.act x = B.act x := by
  rw [adjoint_act hb]
  exact grade_cubic H.positive.ne' hx hc

theorem levi_metric_eigen (hb : IsAdjoint B)
    (H : RootFrame U ρ) (hw : FullRank U.rootWeight) (hx : A.act x = U.linearH ω)
    (hc : ∀ j, ω ⬝ᵥ U.rootWeight j = 0 ∨ ω ⬝ᵥ U.rootWeight j = 1)
    (hr : ∀ j, U.values ω j = 0 → U.E j * X = 0)
    (ht : ∀ a, U.H a * X = (η a:ℂ) • X) :
    quadratic A (zeroMetric B x) * X =
      (rootCasimir (gradeHalf U.rootWeight ω) η:ℂ) • X := by
  have D := metric_form hb (grade_polynomial H hx hc hb)
  rw [D.eigen hb H hx hc hr ht,metric_cartan H hw hx hb,metric_cartan H hw hx hb,
    rootCasimir,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]

theorem levi_killing_eigen (hb : IsAdjoint B)
    (H : RootFrame U ρ) (hx : A.act x = U.linearH ω)
    (hc : ∀ j, ω ⬝ᵥ U.rootWeight j = 0 ∨ ω ⬝ᵥ U.rootWeight j = 1)
    (hr : ∀ j, U.values ω j = 0 → U.E j * X = 0)
    (ht : ∀ a, U.H a * X = (η a:ℂ) • X) :
    quadratic A (zeroKilling B x) * X =
      (leviCasimir (gradeRoots U.rootWeight ω 0) (gradeHalf U.rootWeight ω) η:ℂ) • X := by
  have D := killing_form hb (grade_polynomial H hx hc hb)
  rw [D.eigen hb H hx hc hr ht,killing_cartan H hx hc hb,killing_cartan H hx hc hb,
    leviCasimir,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]

end Kpz.ThermalRegister.Casimir
