import Kpz.ThermalRegister.LeviForms

/-!
# Contraction with an invariant tensor

For a matrix M of coefficients, multiply the corresponding pair of
spin generators in reverse order. Acting on this contraction by a
commutator differentiates the two factors. Because the adjoint matrices
are skew under transposition, the induced action on M is a commutator.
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

def quadraticMap (A : Rep S.𝔤 (Fin n)) : One N →ₗ[ℂ] One n where
  toFun := quadratic A
  map_add' _ _ := by simp only [quadratic,Matrix.add_apply,add_smul,sum_add_distrib]
  map_smul' _ _ := by
    simp only [quadratic,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.smul_sum,
      smul_smul]

lemma quadratic_outer (A : Rep S.𝔤 (Fin n)) (u v : Fin N → ℂ) :
    quadraticMap A (vecMulVec u v) = A.lc v * A.lc u := by
  change quadratic A (vecMulVec u v) = _
  rw [quadratic,A.lc_apply,A.lc_apply,Finset.sum_mul]
  simp only [vecMulVec_apply,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul]

lemma outer_columns (M : One N) :
    M = ∑ a, vecMulVec (M *ᵥ axis a) (axis a) := by
  ext b c
  simp [Matrix.sum_apply,vecMulVec_apply,axis,Matrix.mulVec,dotProduct]

lemma quadratic_action (hb : IsAdjoint B) (A : Rep S.𝔤 (Fin n))
    (v : Fin N → ℂ) (M : One N) :
    adM (A.lc v) (quadraticMap A M) = quadraticMap A (adM (B.lc v) M) := by
  have outer (u w : Fin N → ℂ) :
      adM (A.lc v) (quadraticMap A (vecMulVec u w)) =
      quadraticMap A (adM (B.lc v) (vecMulVec u w)) := by
    have he : adM (B.lc v) (vecMulVec u w) =
        vecMulVec u (B.lc v *ᵥ w) + vecMulVec (B.lc v *ᵥ u) w := by
      rw [ad_apply,mul_vecMulVec,vecMulVec_mul,← mulVec_transpose,
        adjoint_lc_transpose hb,neg_mulVec]
      ext b c
      simp only [Matrix.add_apply,Matrix.sub_apply,vecMulVec_apply,Pi.neg_apply]
      ring
    rw [he,map_add,quadratic_outer,quadratic_outer,quadratic_outer,ad_mul,
      adjoint_lc hb,adjoint_lc hb]
  rw [outer_columns M]
  simp only [map_sum,outer]

lemma LeviForm.commutes (D : LeviForm B x M) (hb : IsAdjoint B)
    (A : Rep S.𝔤 (Fin n)) (hv : B.act x *ᵥ v = 0) :
    Commute (quadratic A M) (A.lc v) := by
  have h := quadratic_action hb A v M
  rw [ad_eq_zero (D.equivariant v hv).symm.eq,map_zero,ad_apply] at h
  exact (sub_eq_zero.mp h).symm

lemma quadratic_roots (U : RootBasis A L J) (hA : A.cT ≠ 0) (M : One N) :
    quadratic A M =
      (∑ a, U.H a * A.lc (M *ᵥ hVec U a)) +
      ∑ j, (U.F j * A.lc (M *ᵥ eVec U j) + U.E j * A.lc (M *ᵥ fVec U j)) := by
  change quadraticMap A M = _
  conv_lhs => rw [← Matrix.mul_one M,coords_identity U hA]
  simp only [Matrix.mul_add,Finset.mul_sum,mul_vecMulVec,map_add,map_sum,
    quadratic_outer,hVec_lc hA,fVec_lc hA,eVec_lc hA]

end Kpz.ThermalRegister.Casimir
