import Kpz.ThermalRegister.Contragredient
import Kpz.ThermalRegister.Coefficients
import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# Register operators as two spins

Flatten a matrix in row order. Left and right multiplication then
become tensor actions on the representation and its dual, while
the trace inner product becomes the standard Hermitian pairing.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker

namespace Kpz.ThermalRegister

variable {N : ℕ} {G : LieAlg N}
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (A : Rep G α) (B : Rep G β)

def flatten : Mat α →ₗ[ℂ] (α × α → ℂ) where
  toFun X := Xᵀ.vec
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem flatten_apply (X : Mat α) (i j : α) : flatten X (i,j) = X i j := rfl

theorem flatten_injective : Function.Injective (flatten (α:=α)) :=
  fun _ _ h => Matrix.ext fun i j => congrFun h (i,j)

theorem flatten_ext {X Y : PairM α α} (h : ∀ M : Mat α, X *ᵥ flatten M = Y *ᵥ flatten M) :
    X = Y :=
  Matrix.mulVec_injective (funext fun x => h (Matrix.of fun i j => x (i,j)))

theorem flatten_kron (L R X : Mat α) :
    (L ⊗ₖ R) *ᵥ flatten X = flatten (L * X * Rᵀ) := by
  change _ *ᵥ (Xᵀ).vec = (L * X * Rᵀ)ᵀ.vec
  rw [Matrix.kronecker_mulVec_vec, transpose_mul, transpose_mul, transpose_transpose, mul_assoc]

theorem flatten_pairing (X Y : Mat α) :
    star (flatten X) ⬝ᵥ flatten Y = pairing X Y := by
  change star (Xᵀ.vec) ⬝ᵥ Yᵀ.vec = _
  rw [star_vec_dotProduct_vec, pairing, ← trace_transpose (Xᴴ * Y), transpose_mul,
    trace_mul_comm]
  rfl

/-- Matrix of a linear map on register matrices in row order. -/
def asPair (P : Module.End ℂ (Mat α)) : PairM α α :=
  Matrix.of fun i j => P (unit j) i.1 i.2

theorem asPair_apply (P : Module.End ℂ (Mat α)) (X : Mat α) :
    asPair P *ᵥ flatten X = flatten (P X) := by
  have he : X = ∑ i, ∑ j, X i j • unit (i,j) := by
    simp only [unit, Matrix.smul_single, smul_eq_mul, mul_one]
    exact Matrix.matrix_eq_sum_single _
  funext p
  conv_rhs => rw [he]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    mulVec, dotProduct, Fintype.sum_prod_type, smul_eq_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  exact mul_comm _ _

theorem asPair_mul (P Q : Module.End ℂ (Mat α)) : asPair P * asPair Q = asPair (P ∘ₗ Q) :=
  flatten_ext fun X => by rw [← mulVec_mulVec, asPair_apply, asPair_apply, asPair_apply]; rfl

theorem asPair_zero : asPair (0 : Module.End ℂ (Mat α)) = 0 :=
  flatten_ext fun _ => by rw [zero_mulVec, asPair_apply, LinearMap.zero_apply, map_zero]

theorem asPair_star {P : Module.End ℂ (Mat α)}
    (h : ∀ X Y, pairing (P X) Y = pairing X (P Y)) :
    (asPair P)ᴴ = asPair P := by
  ext p q
  have he := h (unit p) (unit q)
  rw [← pairing_swap, pairing_unit, pairing_unit] at he
  exact he

theorem flatten_spin (a : Fin N) (X : Mat α) :
    (siteL A a + siteR (contra A) a) *ᵥ flatten X = flatten (adM (A.T a) X) := by
  rw [add_mulVec, siteL, siteR, flatten_kron, flatten_kron, transpose_one,
    Matrix.mul_one, Matrix.one_mul]
  simp only [contra, transpose_neg, transpose_transpose, Matrix.mul_neg, ad_apply,
    sub_eq_add_neg, map_add, map_neg]

end Kpz.ThermalRegister
