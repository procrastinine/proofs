import Kpz.Yangian.RationalBraid
import Kpz.LaxFamily.SectorChain

/-!
# Transposition on the auxiliary spin

Reversing the order of the auxiliary matrix multiplication changes
the sign of its infinitesimal action. The site multiplication keeps
its order. This gives the two tensor factors of a conjugation map.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker

namespace Kpz.ThermalRegister

variable {N : ℕ} {G : LieAlg N}
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (A : Rep G α) (B : Rep G β)

/-- The contragredient in the dual basis. -/
def contra : Rep G α where
  T a := -(A.T a)ᵀ
  herm a := by
    rw [conjTranspose_neg]
    exact congrArg Neg.neg (congrArg Matrix.transpose (A.herm a))
  comm a b := by
    have h := congrArg Matrix.transpose (A.comm a b)
    simp only [transpose_sub, transpose_mul, transpose_smul, transpose_sum] at h
    simp only [neg_mul, mul_neg, neg_neg, smul_neg, sum_neg_distrib, ← h, neg_sub]
  irred M hm := by
    have hc (a : Fin N) : Mᵀ * A.T a = A.T a * Mᵀ := by
      have h := congrArg Matrix.transpose (hm a)
      simpa only [transpose_mul, transpose_neg, transpose_transpose, neg_mul, mul_neg,
        neg_inj] using h.symm
    obtain ⟨z,hz⟩ := A.irred _ hc
    refine ⟨z, ?_⟩
    simpa only [transpose_transpose, transpose_smul, transpose_one] using
      congrArg Matrix.transpose hz
  cT := A.cT
  trace_orth a b := by
    rw [neg_mul, mul_neg, neg_neg, ← transpose_mul, ntr, trace_transpose,
      Matrix.trace_mul_comm]
    exact A.trace_orth a b

/-- Partial transpose on the first of two spins. -/
def pt : Module.End ℂ (PairM α β) where
  toFun M := Matrix.of fun i j => M (j.1,i.2) (i.1,j.2)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

theorem pt_apply (M : PairM α β) (i j : α) (a b : β) :
    pt M (i,a) (j,b) = M (j,a) (i,b) := rfl

theorem pt_block (M : PairM α β) (a b : β) :
    blkM (pt M) a b = (blkM M a b)ᵀ := rfl

variable (M : PairM α β) (a : Fin N)

theorem kron_neg_left (X : Matrix α α ℂ) (Y : Matrix β β ℂ) :
    (-X) ⊗ₖ Y = -(X ⊗ₖ Y) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [kronecker_apply, Matrix.neg_apply, neg_mul]

theorem pt_left_in :
    pt (siteL A a * M) = -(pt M * siteL (contra A) a) := by
  change _ = -(pt M * ((-(A.T a)ᵀ) ⊗ₖ _))
  rw [kron_neg_left, mul_neg, neg_neg]
  exact blkM_ext fun i j => by
    rw [pt_block, siteL, blkM_kron_mul, transpose_mul, blkM_mul_kron, pt_block]

theorem pt_left_out :
    pt (M * siteL A a) = -(siteL (contra A) a * pt M) := by
  change _ = -(((-(A.T a)ᵀ) ⊗ₖ _) * pt M)
  rw [kron_neg_left, neg_mul, neg_neg]
  exact blkM_ext fun i j => by
    rw [pt_block, siteL, blkM_mul_kron, transpose_mul, blkM_kron_mul, pt_block]

theorem pt_right_in : pt (siteR B a * M) = siteR B a * pt M :=
  blkM_ext fun i j => by
    simp only [pt_block, siteR, blkM_onekron_mul, transpose_sum, transpose_smul]

theorem pt_right_out : pt (M * siteR B a) = pt M * siteR B a :=
  blkM_ext fun i j => by
    simp only [pt_block, siteR, blkM_mul_onekron, transpose_sum, transpose_smul]

theorem pt_symmetry (h : Commute M (siteL A a + siteR B a)) :
    Commute (pt M) (siteL (contra A) a + siteR B a) := by
  have he := congrArg pt h.eq
  rw [mul_add, add_mul, map_add, map_add, pt_left_in, pt_left_out, pt_right_in,
    pt_right_out] at he
  rw [commute_iff_eq, mul_add, add_mul]
  linear_combination (norm := module) he

end Kpz.ThermalRegister
