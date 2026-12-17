import Kpz.ThermalRegister.Vectorization
import Kpz.ThermalRegister.CrossingBraid

/-!
# Site entries of the crossed braid

At the crossing parameter, the product on one side acts on register
matrices by conjugation. The other product acts by the adjoint of
the reverse conjugation. This calculation requires only unitarity
and the order of the three tensor legs.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker

namespace Kpz.ThermalRegister

variable {N : ℕ} {G : LieAlg N}
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (A : Rep G α) (B : Rep G β)

/-- Fix the incoming and outgoing indices of the physical spin. -/
def physical (a b : β) : TripleM α α β →ₗ[ℂ] PairM α α where
  toFun M := Matrix.of fun i j => M (i.1,i.2,a) (j.1,j.2,b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem physical_apply (a b : β) (M : TripleM α α β) (i j : α × α) :
    physical a b M i j = M (i.1,i.2,a) (j.1,j.2,b) := rfl

theorem physical_mul (a b : β) (M P : TripleM α α β) :
    physical a b (M * P) = ∑ c, physical a c M * physical c b P := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [physical_apply, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => Finset.sum_comm

theorem physical_first (a b : β) (M : PairM α α) :
    physical a b (emb12 M) = if a = b then M else 0 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases h : a = b <;> simp [physical_apply, emb12_apply,h]

theorem physical_left (a b : β) (M : PairM α α) (P : TripleM α α β) :
    physical a b (emb12 M * P) = M * physical a b P := by
  rw [physical_mul]
  simp only [physical_first, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

theorem physical_right (a b : β) (M : PairM α α) (P : TripleM α α β) :
    physical a b (P * emb12 M) = physical a b P * M := by
  rw [physical_mul]
  simp only [physical_first, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]

theorem physical_middle (a b : β) (M : PairM α β) :
    physical a b (emb13 M) = blkM M a b ⊗ₖ 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [physical_apply, emb13_apply, kronecker_apply, Matrix.one_apply]
  rfl

theorem physical_last (a b : β) (M : PairM α β) :
    physical a b (emb23 M) = 1 ⊗ₖ blkM M a b := by
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [physical_apply, emb23_apply, kronecker_apply, Matrix.one_apply]
  rfl

theorem block_mul (a b : β) (M P : PairM α β) :
    blkM (M * P) a b = ∑ c, blkM M a c * blkM P c b := by
  ext i j
  simp only [blkM, of_apply, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem physical_entry (a b : β) (M P : PairM α β) (X : Mat α) :
    physical a b (emb13 M * emb23 (pt P)) *ᵥ flatten X =
      flatten (blkM (M * (X ⊗ₖ 1) * P) a b) := by
  rw [physical_mul, sum_mulVec, block_mul, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [physical_middle, physical_last, pt_block, ← mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, flatten_kron, transpose_transpose, blkM_mul_kron]

theorem physical_adjoint (a b : β) (M P : PairM α β) :
    physical a b (emb23 (pt P) * emb13 M) =
    (physical b a (emb13 Mᴴ * emb23 (pt Pᴴ)))ᴴ := by
  have hs (X : TripleM α α β) : physical a b Xᴴ = (physical b a X)ᴴ := rfl
  have ht : (emb23 (ι:=α) (pt Pᴴ))ᴴ = emb23 (pt P) := by
    ext ⟨i,j,c⟩ ⟨k,l,d⟩
    by_cases h : i = k
    · subst k
      simp [conjTranspose_apply, emb23_apply, pt_apply]
    simp [conjTranspose_apply, emb23_apply, pt_apply, h, Ne.symm h]
  rw [← hs, conjTranspose_mul, ht, emb13_conjTranspose, conjTranspose_conjTranspose]

theorem braid_entry {D : PairM α α} {M P : PairM α β}
    (h : braidDiff D M P = 0) (a b : β) :
    D * physical a b (emb13 M * emb23 P) =
      physical a b (emb23 P * emb13 M) * D := by
  rw [braidDiff, sub_eq_zero, mul_assoc] at h
  rw [← physical_left, h, physical_right]

end Kpz.ThermalRegister
