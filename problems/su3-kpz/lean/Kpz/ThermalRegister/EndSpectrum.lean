import Kpz.ThermalRegister.Vectorization
import Kpz.ThermalCurrent.VertexGenerator

/-!
# The tensor spectrum on the register and its dual

The projections of an adjoint decomposition on the register give
a pair spectrum after vectorization. The eigenvalues of the
two-spin coupling differ from half the adjoint Casimir eigenvalues
by a common scalar.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker

namespace Kpz.ThermalRegister

variable {N : ℕ} {G : LieAlg N}
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (A : Rep G α) (B : Rep G β)

open Kpz.ThermalCurrent

variable [Nonempty α]

theorem casimir_product (X : Mat α) :
    A.cas X = (2:ℂ) • ((((N:ℝ)*A.cT:ℝ):ℂ) • X - ∑ b, A.T b * X * A.T b) := by
  have he (T : Mat α) :
      T * (T * X - X * T) - (T * X - X * T) * T =
      T*T*X + X*(T*T) - (2:ℂ) • (T*X*T) := by
    rw [two_smul]
    noncomm_ring
  rw [Rep.cas]
  simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [← Finset.sum_mul, ← Finset.mul_sum, generator_casimir, smul_mul_assoc,
    mul_smul_comm, Matrix.one_mul, Matrix.mul_one, smul_sub, two_smul, two_smul]

theorem flatten_pairX (X : Mat α) :
    pairX A (contra A) *ᵥ flatten X =
      flatten ((1/2:ℂ) • A.cas X - (((N:ℝ)*A.cT:ℝ):ℂ) • X) := by
  rw [casimir_product, smul_smul, show (1/2:ℂ)*2 = 1 by norm_num, one_smul,
    sub_right_comm, sub_self, zero_sub]
  simp only [pairX, sum_mulVec, flatten_kron, contra, transpose_neg, transpose_transpose,
    Matrix.mul_neg, map_neg, map_sum, sum_neg_distrib]

variable {A} (Sec : LaxData.Sectors A.T)
    (e : Fin (Sec.k+1) → ℝ) (hc : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)

/-- A pair spectrum on A ⊗ A* associated to a register decomposition. -/
def endSpectrum : PairSpectrum A (contra A) (Fin (Sec.k+1)) where
  P i := asPair (Sec.P i)
  x i := e i / 2 - N * A.cT
  complete := flatten_ext fun X => by
    rw [sum_mulVec, one_mulVec]
    simp only [asPair_apply, ← map_sum, Sec.sum_apply]
  nonzero i := by
    intro h
    refine Sec.nonzero i (LinearMap.ext fun X => flatten_injective ?_)
    rw [← asPair_apply, h, zero_mulVec, LinearMap.zero_apply, map_zero]
  herm i := asPair_star (Sec.selfadj i)
  idem i := by rw [asPair_mul, Sec.idem]
  orth i j h := by rw [asPair_mul, Sec.orth i j h, asPair_zero]
  inv i a := by
    apply flatten_ext
    intro X
    rw [← mulVec_mulVec, ← mulVec_mulVec, flatten_spin, asPair_apply, asPair_apply,
      flatten_spin, Sec.P_adM]
  eig i := by
    refine flatten_ext fun X => ?_
    rw [← mulVec_mulVec, smul_mulVec, asPair_apply, flatten_pairX, hc, smul_smul,
      ← sub_smul, map_smul]
    push_cast
    congr 1
    ring

theorem endSpectrum_apply (i : Fin (Sec.k+1)) (X : Mat α) :
    (endSpectrum Sec e hc).P i *ᵥ flatten X = flatten (Sec.P i X) := asPair_apply _ _

end Kpz.ThermalRegister
