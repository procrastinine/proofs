import Kpz.ThermalRegister.LeviQuadratic

/-!
# Cartan evaluation of a grade-zero invariant form

Application of an invariant form to a Cartan element gives another
Cartan element. Its eigenvalue on a weight vector is obtained by
pairing the form directly with the weight.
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

def cVec (R : RootBasis V L J) (u : L → ℝ) := coords V (R.linearH u)

lemma cVec_sum (R : RootBasis V L J) (u : L → ℝ) :
    cVec R u = ∑ a, (u a:ℂ) • hVec R a := by
  simp only [cVec,hVec,RootBasis.linearH,map_sum,map_smul]

lemma cVec_lc (hV : V.cT ≠ 0) (R : RootBasis V L J) (u : L → ℝ) :
    V.lc (cVec R u) = R.linearH u := lc_coords hV (linearH_mem _ _)

lemma cVec_act (hA : A.cT ≠ 0) (hb : IsAdjoint B) (U : RootBasis A L J)
    (u : L → ℝ) : B.lc (cVec U u) = adH S.𝔤 (direction U u) := by
  rw [cVec,coords_linearH hA (direction_act U hA u),← B.act_eq_lc,adjoint_act hb]

lemma compact_cartan (hA : A.cT ≠ 0) (hx : A.act x = U.linearH ω)
    (hb : IsAdjoint B) (u : L → ℝ) :
    B.act x *ᵥ cVec U u = 0 := by
  simp only [cVec_sum,adjoint_act hb,mulVec_sum,mulVec_smul,ad_hVec hA hx,smul_zero,
    sum_const_zero]

lemma LeviForm.covariance (D : LeviForm B x M) (hb : IsAdjoint B)
    (A : Rep S.𝔤 (Fin n)) (hv : B.act x *ᵥ v = 0) (w : Fin N → ℂ) :
    adM (A.lc v) (A.lc (M *ᵥ w)) = A.lc (M *ᵥ B.lc v *ᵥ w) := by
  rw [← adjoint_lc hb,mulVec_mulVec,(D.equivariant v hv).symm.eq,← mulVec_mulVec]

lemma LeviForm.cartan (D : LeviForm B x M) (hb : IsAdjoint B)
    (hA : A.cT ≠ 0) (hx : A.act x = U.linearH ω)
    {w : Fin N → ℂ} (a : L) :
    adM (U.H a) (A.lc (M *ᵥ w)) = A.lc (M *ᵥ B.lc (hVec U a) *ᵥ w) := by
  have hv : B.act x *ᵥ hVec U a = 0 := by
    rw [adjoint_act hb,ad_hVec hA hx]
  rw [← hVec_lc hA U a,D.covariance hb A hv]

lemma LeviForm.cartan_zero (D : LeviForm B x M) (hb : IsAdjoint B)
    (hA : A.cT ≠ 0) (hx : A.act x = U.linearH ω) (u : L → ℝ) (a : L) :
    adM (U.H a) (A.lc (M *ᵥ cVec U u)) = 0 := by
  have hv : B.lc (hVec U a) *ᵥ cVec U u = 0 := by
    apply A.lc_injective hA
    rw [adjoint_lc hb,hVec_lc hA,cVec_lc hA,ad_skew,linearH_cartan,neg_zero,map_zero]
  rw [D.cartan hb hA hx,hv,mulVec_zero,map_zero]

lemma cartan_on_weight (hA : A.cT ≠ 0)
    (hc : ∀ a, U.H a * X = (η a:ℂ) • X)
    (hv : ∀ a, adM (U.H a) (A.lc v) = 0) :
    A.lc v * X = (cVec U η ⬝ᵥ v) • X := by
  have he := U.cartan_projection (LinearMap.mem_range_self A.lc v) hv
  have h : A.lc v = ∑ a, (hVec U a ⬝ᵥ v) • U.H a := by
    apply smul_right_injective _ (Complex.ofReal_ne_zero.mpr hA)
    simpa only [hVec,coords_pair hA,Finset.smul_sum,smul_smul] using he
  rw [h,cVec_sum,Matrix.sum_mul,sum_dotProduct,Finset.sum_smul]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.smul_mul,hc,smul_dotProduct,smul_eq_mul,smul_smul,mul_comm]

lemma LeviForm.apply_weight (D : LeviForm B x M) (hb : IsAdjoint B)
    (hA : A.cT ≠ 0) (hx : A.act x = U.linearH ω)
    (hc : ∀ a, U.H a * X = (η a:ℂ) • X) (u : L → ℝ) :
    A.lc (M *ᵥ cVec U u) * X = (cVec U η ⬝ᵥ M *ᵥ cVec U u) • X :=
  cartan_on_weight hA hc (D.cartan_zero hb hA hx u)

end Kpz.ThermalRegister.Casimir
