import Kpz.ThermalRegister.RootDirection

/-!
# The Cartan and root resolution of the adjoint identity

Apply the spin coordinate map to the root expansion. This gives a
resolution of the identity on the Lie algebra, usable for contractions
with arbitrary bilinear forms.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalCurrent Kpz.CurrentBound
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister.Casimir

variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin n)} {S : Setting N d}
variable {L J : Type} [Fintype L] [Fintype J] {R : RootBasis V L J}
  {ρ ω η : L → ℝ} {x : Fin N → ℝ} {s : ℝ} {X : Matrix (Fin n) Unit ℂ}

def hVec (R : RootBasis V L J) (a : L) := coords V (R.H a)
def eVec (R : RootBasis V L J) (j : J) := coords V (R.E j)
def fVec (R : RootBasis V L J) (j : J) := coords V (R.F j)

lemma hVec_lc (hV : V.cT ≠ 0) (R : RootBasis V L J) (a : L) :
    V.lc (hVec R a) = R.H a := lc_coords hV (R.cartan a)

lemma eVec_lc (hV : V.cT ≠ 0) (R : RootBasis V L J) (j : J) :
    V.lc (eVec R j) = R.E j := lc_coords hV (R.root j)

lemma fVec_lc (hV : V.cT ≠ 0) (R : RootBasis V L J) (j : J) :
    V.lc (fVec R j) = R.F j := lc_coords hV (lieImage_star (R.root j))

lemma coords_pair (hV : V.cT ≠ 0) (M : One n) (v : Fin N → ℂ) :
    ntr (M * V.lc v) = (V.cT:ℂ) * (coords V M ⬝ᵥ v) := by
  rw [ntr_mul_comm,V.lc_apply,Finset.sum_mul,ntr_sum,dotProduct,Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  change ntr (v a • V.T a * M) = (V.cT:ℂ)*(((V.cT:ℂ)⁻¹*ntr (V.T a * M)) * v a)
  rw [smul_mul_assoc,ntr_smul,← mul_assoc,← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hV),one_mul,mul_comm]

lemma coords_pair' (hV : V.cT ≠ 0) (M : One n) {P : One n}
    (hp : P ∈ lieImage V) :
    ntr (M * P) = (V.cT:ℂ) * (coords V M ⬝ᵥ coords V P) := by
  simpa only [lc_coords hV hp] using coords_pair hV M (coords V P)

lemma coords_expansion (R : RootBasis V L J) (hV : V.cT ≠ 0) (v : Fin N → ℂ) :
    v = (∑ a, (hVec R a ⬝ᵥ v) • hVec R a) +
      ∑ j, ((fVec R j ⬝ᵥ v) • eVec R j + (eVec R j ⬝ᵥ v) • fVec R j) := by
  have he := congrArg (coords V) (R.lie_expansion (LinearMap.mem_range_self V.lc v))
  apply smul_right_injective _ (Complex.ofReal_ne_zero.mpr hV)
  simp only [map_smul,map_add,map_sum,coords_lc hV,coords_pair hV] at he
  simpa only [smul_add,Finset.smul_sum,smul_smul,hVec,eVec,fVec] using he

lemma coords_identity (R : RootBasis V L J) (hV : V.cT ≠ 0) :
    (1 : One N) = (∑ a, vecMulVec (hVec R a) (hVec R a)) +
      ∑ j, (vecMulVec (eVec R j) (fVec R j) + vecMulVec (fVec R j) (eVec R j)) := by
  refine Matrix.ext_iff_mulVec.2 fun v => ?_
  have hv (y z : Fin N → ℂ) : vecMulVec y z *ᵥ v = (z ⬝ᵥ v) • y := by
    ext i
    simp only [mulVec,dotProduct,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  simp only [one_mulVec,add_mulVec,sum_mulVec,hv]
  exact coords_expansion R hV v

lemma coords_trace (R : RootBasis V L J) (hV : V.cT ≠ 0) (M : One N) :
    trace M = (∑ a, (M *ᵥ hVec R a) ⬝ᵥ hVec R a) +
      ∑ j, ((M *ᵥ eVec R j) ⬝ᵥ fVec R j + (M *ᵥ fVec R j) ⬝ᵥ eVec R j) := by
  conv_lhs => rw [← Matrix.mul_one M,coords_identity R hV]
  simp only [Matrix.mul_add,Finset.mul_sum,Matrix.trace_add,Matrix.trace_sum,
    mul_vecMulVec,Matrix.trace_vecMulVec]

end Kpz.ThermalRegister.Casimir
