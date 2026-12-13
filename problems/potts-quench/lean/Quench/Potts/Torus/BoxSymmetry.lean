module

public import Quench.Potts.Torus.BoxMark

/-!
# Translation and colour relabelling of a local insertion

Both symmetries follow already from the entries of the one-row
transfer. They act on all input rows of an insertion at once.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.SpinTorus

open Matrix Heat
variable {C : Type*} {j n m t a b : ℕ} {r c d l : ℝ} {P : Bulk l}
variable [Fintype C] [DecidableEq C] [Nonempty C]
local notation "X" => (Fin n → C)
local notation "B" => transfer C n (scale P) (bond l)

theorem transfer_perm (D : Calibrated C P) (u : Equiv.Perm X)
    (hu : (T (finRotate n) (bond l)).submatrix u u = T (finRotate n) (bond l)) :
    (B).submatrix u u = B := by
  rw [transfer_gram_eq _ _ (bond_dual D)]
  have ht : ((T (finRotate n) (bond l))ᵀ).submatrix u u = (T (finRotate n) (bond l))ᵀ :=
    congrArg transpose hu
  rw [submatrix_smul,Pi.smul_apply,Pi.smul_apply,← submatrix_mul_equiv _ _ _ u,ht,hu]

def rowMove (C : Type*) (n : ℕ) : Equiv.Perm (Fin n → C) :=
  (finRotate n).symm.arrowCongr (Equiv.refl C)

theorem transfer_rotate (D : Calibrated C P) :
    (B).submatrix (rowMove C n) (rowMove C n) = B := by
  apply transfer_perm D
  ext x y
  rw [submatrix_apply]
  unfold T row
  conv_rhs => rw [← Equiv.prod_comp (finRotate n)]
  rfl

theorem transfer_global (D : Calibrated C P) (g : Equiv.Perm C) :
    (B).submatrix (Twist.global (Fin n) g) (Twist.global (Fin n) g) = B := by
  apply transfer_perm D
  ext x y
  simp [T,row,δ,Twist.global_apply]

namespace BoxMark

variable [NeZero n]

theorem matrix_rotate (Y : BoxMark C j) (D : Calibrated C P) (p : Fin n) :
    (Y.matrix P p).submatrix (rowMove C n) (rowMove C n) =
      Y.matrix P (finRotate n p) := by
  rw [matrix,Local.insert_perm (transfer_rotate D),matrix]
  congr 1
  funext z
  unfold view
  congr 1
  funext i a
  change z i (finRotate n (p+Fin.ofNat n a.val)) = _
  rw [finRotate_apply,finRotate_apply,add_right_comm]

theorem matrix_global (Y : BoxMark C j) (D : Calibrated C P)
    (g : Equiv.Perm C) (h : Y.neutral g) (p : Fin n) :
    (Y.matrix P p).submatrix (Twist.global (Fin n) g) (Twist.global (Fin n) g) =
      Y.matrix P p := by
  rw [matrix,Local.insert_perm (transfer_global D g)]
  exact congrArg (Local.insert _)
    (funext fun z => h (fun i a => z i (p+Fin.ofNat n a.val)))

end BoxMark

end Quench.Potts.SpinTorus
