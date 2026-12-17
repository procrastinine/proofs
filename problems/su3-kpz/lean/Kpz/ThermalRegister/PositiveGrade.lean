import Kpz.ThermalRegister.LeviCartan

/-!
# The top grade of the adjoint action

The positive-grade subspace is preserved by Cartan and all raising
operators. Every raising operator has trace zero there. The trace
of a Cartan element on this subspace is half its adjoint trace pairing
with the grading element.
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

variable {W : One N}

def posGrade (W : One N) := negGrade (-W)

lemma posGrade_formula (W : One N) : posGrade W = (1/2:ℂ) • (W*W+W) := by
  rw [posGrade,negGrade,neg_mul_neg,sub_neg_eq_add]

lemma posGrade_herm (hw : Wᴴ=W) : (posGrade W)ᴴ = posGrade W :=
  negGrade_herm (by rw [conjTranspose_neg,hw])

lemma posGrade_idem (hw : W*W*W=W) : posGrade W * posGrade W = posGrade W :=
  negGrade_idem (by rw [neg_mul_neg,Matrix.mul_neg,hw])

lemma posGrade_comm (hc : Commute W M) : Commute (posGrade W) M := by
  rw [posGrade_formula]
  exact ((hc.mul_left hc).add_left hc).smul_left _

lemma posGrade_eigen (hw : W*W*W=W) : W * posGrade W = posGrade W := by
  have he := negGrade_eigen (W:=-W) (by rw [neg_mul_neg,Matrix.mul_neg,hw])
  rw [Matrix.neg_mul,neg_inj] at he
  exact he

lemma posGrade_invariant (hw : W*W*W=W) (hc : Commute W M) :
    posGrade W * M * posGrade W = M * posGrade W := by
  rw [(posGrade_comm hc).eq,Matrix.mul_assoc,posGrade_idem hw]

lemma posGrade_raises (hw : W*W*W=W) (he : adM W M = M) : M * posGrade W = 0 := by
  rw [ad_apply,sub_eq_iff_eq_add] at he
  have ht : W*(M*posGrade W) = (2:ℂ) • (M*posGrade W) := by
    rw [← Matrix.mul_assoc,he,add_mul,Matrix.mul_assoc,posGrade_eigen hw,two_smul]
  have h := congrArg (fun U => U * (M*posGrade W)) hw
  simp only [Matrix.mul_assoc,ht,mul_smul_comm,smul_smul] at h
  by_contra hn
  have hn' := smul_left_injective ℂ hn h
  norm_num at hn'

lemma posGrade_cartan (hA : A.cT ≠ 0) (hx : A.act x = U.linearH ω)
    (hb : IsAdjoint B) (a : L) :
    Commute (B.act x) (B.lc (hVec U a)) := by
  apply levi_comm hb
  rw [adjoint_act hb,ad_hVec hA hx]

lemma posGrade_root (hA : A.cT ≠ 0) (hx : A.act x = U.linearH ω)
    (hc : ∀ j, ω ⬝ᵥ U.rootWeight j = 0 ∨ ω ⬝ᵥ U.rootWeight j = 1)
    (hb : IsAdjoint B) (j : J) :
    posGrade (B.act x) * B.lc (eVec U j) * posGrade (B.act x) =
      B.lc (eVec U j) * posGrade (B.act x) := by
  have hw : B.act x*B.act x*B.act x=B.act x := by
    rw [adjoint_act hb]
    exact grade_cubic hA hx hc
  rcases hc j with hj|hj
  · apply posGrade_invariant hw
    apply levi_comm hb
    rw [adjoint_act hb,ad_eVec hA hx,hj,Complex.ofReal_zero,zero_smul]
  have hh : adM (B.act x) (B.lc (eVec U j)) = B.lc (eVec U j) := by
    rw [ad_apply,B.comm_act_lc,ad_eVec hA hx,hj,Complex.ofReal_one,one_smul]
  rw [Matrix.mul_assoc,posGrade_raises hw hh,Matrix.mul_zero]

lemma posGrade_trace_root (hA : A.cT ≠ 0) (hx : A.act x = U.linearH ω)
    (hb : IsAdjoint B) (j : J) :
    trace (B.lc (eVec U j) * posGrade (B.act x)) = 0 := by
  obtain ⟨a,ha⟩ := U.nonzero j
  have he : B.lc (hVec U a) *ᵥ eVec U j = (U.w a j:ℂ) • eVec U j := by
    apply A.lc_injective hA
    rw [adjoint_lc hb,hVec_lc hA,eVec_lc hA,U.eig,map_smul,eVec_lc hA]
  have ht := trace_ad_zero (posGrade_comm (posGrade_cartan hA hx hb a)).eq
    (B.lc (eVec U j))
  rw [← adjoint_lc hb,he,map_smul,mul_smul_comm,Matrix.trace_smul,smul_eq_mul,
    Matrix.trace_mul_comm] at ht
  exact (mul_eq_zero.mp ht).resolve_left (Complex.ofReal_ne_zero.mpr ha)

lemma posGrade_trace_pair (hb : IsAdjoint B) (x y : Fin N → ℝ) :
    trace (B.act y * posGrade (B.act x)) = ((S.𝔤.Cadj/2 * (x ⬝ᵥ y):ℝ):ℂ) := by
  rw [posGrade_formula,mul_smul_comm,mul_add,Matrix.trace_smul,Matrix.trace_add,
    symmetric_trace (grade_transpose hb _) (grade_transpose hb _),zero_add,
    Matrix.trace_mul_comm,adjoint_act hb,adjoint_act hb,adjoint_trace_pair hb,
    smul_eq_mul]
  push_cast
  ring

theorem posGrade_trace_cartan [Nonempty J] (H : RootFrame U ρ)
    (hw : FullRank U.rootWeight) (hx : A.act x = U.linearH ω)
    (hb : IsAdjoint B) (a : L) :
    trace (B.lc (hVec U a) * posGrade (B.act x)) = ((S.𝔤.Cadj/2 * ω a:ℝ):ℂ) := by
  classical
  let e : L → ℝ := Pi.single a 1
  have h := direction_act U H.positive.ne' e
  have he : U.linearH e = U.H a := U.linearH_single a
  rw [hVec,← he,coords_linearH H.positive.ne' h,← B.act_eq_lc,
    posGrade_trace_pair hb,direction_pair H hw hx h]
  simp [e,dotProduct,Pi.single_apply]

end Kpz.ThermalRegister.Casimir
