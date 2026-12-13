module

public import Quench.Matrices.GramExponential
public import Quench.Three.Fusion.Tensor

/-!
# A function of consecutive rows as a transfer matrix

We multiply by one unmarked edge on either side of the observed
rows. A reflection-symmetric measurement then has a symmetric
matrix, even when it depends jointly on all rows of the interval.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Heat.Local

open Potts Matrix
variable {X : Type*} [Fintype X] [DecidableEq X]
    {n j m k t a b : ℕ} {A : Matrix X X ℝ}
    {F G : (Fin j → X) → ℝ} {u : Equiv.Perm X}

def projector (x : X) : Matrix X X ℝ := diagonal fun y => if x=y then 1 else 0

theorem projector_sum : ∑ x : X, projector x = (1 : Matrix X X ℝ) := by
  ext a b
  by_cases h : a=b
  · simp [Matrix.sum_apply,projector,Matrix.one_apply,h]
  simp [Matrix.sum_apply,projector,h]

def chain (A : Matrix X X ℝ) (z : Fin j → X) :=
  ringProduct fun i => projector (z i) * A

def kernel (A : Matrix X X ℝ) (F : (Fin j → X) → ℝ) :=
  ∑ z : Fin j → X, F z • chain A z

def insert (A : Matrix X X ℝ) (F : (Fin j → X) → ℝ) := A * kernel A F

theorem chain_sum (A : Matrix X X ℝ) (j : ℕ) :
    ∑ z : Fin j → X, chain A z = A^j := by
  rw [show (∑ z : Fin j → X, chain A z) = ringProduct
      (fun _ : Fin j => ∑ x, projector x * A) from
    (ringProduct_sum (fun _ : Fin j => fun x => projector x * A)).symm]
  rw [← Finset.sum_mul,projector_sum,one_mul,ringProduct_const]

theorem insert_const (A : Matrix X X ℝ) (j : ℕ) (c : ℝ) :
    insert A (fun _ : Fin j → X => c) = c • A^(j+1) := by
  rw [insert,kernel,← Finset.smul_sum,chain_sum,Matrix.mul_smul,pow_succ']

theorem insert_sub (A : Matrix X X ℝ) (F G : (Fin j → X) → ℝ) :
    insert A (fun z => F z-G z) = insert A F - insert A G := by
  simp only [insert,kernel,sub_smul,sum_sub_distrib,mul_sub]

theorem chain_tail (A : Matrix X X ℝ) (z : Fin (j+1) → X) :
    chain A z = projector (z 0) * A * chain A (fun i : Fin j => z i.succ) :=
  ringProduct_succ _

theorem chain_head (A : Matrix X X ℝ) (z : Fin (j+1) → X) :
    chain A z = chain A (fun i : Fin j => z i.castSucc) *
      (projector (z (Fin.last j)) * A) := by
  rw [chain,ringProduct,List.ofFn_succ',List.prod_concat]
  rfl

theorem chain_reverse (ha : Aᵀ = A) (z : Fin j → X) :
    (A * chain A z)ᵀ = A * chain A (fun i => z i.rev) := by
  induction j with
  | zero => simp [chain,ringProduct,ha]
  | succ j ih =>
    rw [chain_tail A z,chain_head A (fun i => z i.rev)]
    simp only [Fin.rev_castSucc,Fin.rev_last]
    rw [mul_assoc (projector _),← mul_assoc A,transpose_mul,ih,
      transpose_mul,ha,projector,diagonal_transpose]
    simp only [mul_assoc]

theorem insert_symmetric (ha : Aᵀ = A)
    (hf : ∀ z, F (fun i => z i.rev) = F z) :
    (insert A F)ᵀ = insert A F := by
  simp only [insert,kernel,Finset.mul_sum,Matrix.mul_smul,transpose_sum,
    transpose_smul,chain_reverse ha]
  conv_rhs => rw [← Equiv.sum_comp ((Fin.revPerm (n := j)).symm.arrowCongr (Equiv.refl X))]
  exact sum_congr rfl fun z _ => congrArg (· • (A * chain A (fun i => z i.rev))) (hf z).symm

omit [Fintype X] in
theorem projector_perm (u : Equiv.Perm X) (x : X) :
    (projector (u x)).submatrix u u = projector x := by
  simp [projector,submatrix_diagonal_equiv,Function.comp_def]

theorem chain_perm (hu : A.submatrix u u = A) (z : Fin j → X) :
    (chain A (fun i => u (z i))).submatrix u u = chain A z := by
  induction j with
  | zero =>
    simp only [chain,ringProduct,List.ofFn_zero,List.prod_nil]
    ext a b
    simp [Matrix.one_apply]
  | succ j ih =>
    rw [chain_tail,chain_tail A z,← submatrix_mul_equiv _ _ _ u,
      ← submatrix_mul_equiv _ _ _ u,projector_perm,hu,ih]

theorem insert_perm (hu : A.submatrix u u = A) (F : (Fin j → X) → ℝ) :
    (insert A F).submatrix u u = insert A (fun z => F (fun i => u (z i))) := by
  rw [insert,← submatrix_mul_equiv _ _ _ u,hu,insert]
  congr 1
  unfold kernel
  rw [← Equiv.sum_comp ((Equiv.refl (Fin j)).arrowCongr u)]
  ext a b
  simp only [submatrix_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  refine sum_congr rfl fun z _ => ?_
  exact congrArg (F (fun i => u (z i)) * ·)
    (congrArg (fun M => M a b) (chain_perm hu z))

end Quench.Heat.Local
