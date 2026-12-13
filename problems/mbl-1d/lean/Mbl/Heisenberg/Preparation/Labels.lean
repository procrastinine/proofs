module

public import Mbl.Heisenberg.Preparation.PairTest
public import Mbl.Localization.Heavy.NearSpectra

/-!
# Matching eigenstates with spin labels
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory
open scoped Matrix.Norms.L2Operator

namespace Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Mat ι}

namespace Frame

variable (f : Frame A)

def permute (p : Equiv.Perm ι) : Frame A where
  U := f.U.submatrix id p
  E := f.E ∘ p
  unit := (Localization.Heavy.permute_basis p f.unit f.diag).1
  diag := (Localization.Heavy.permute_basis p f.unit f.diag).2

lemma permute_slope (p : Equiv.Perm ι) (B : Mat ι) (i : ι) :
    (f.permute p).slope B i = f.slope B (p i) := by
  simp only [permute,slope,coords,Matrix.mul_apply,Matrix.star_apply,submatrix_apply,id_eq]

lemma nonzero_diagonal : ∃ p : Equiv.Perm ι, ∀ i, (f.permute p).U i i ≠ 0 := by
  have hd := Matrix.det_ne_zero_of_right_inverse (Unitary.mem_iff.mp f.unit).2
  rw [Matrix.det_apply] at hd
  obtain ⟨p,_,hp⟩ := exists_ne_zero_of_sum_ne_zero hd
  have hn (i : ι) : f.U (p i) i ≠ 0 := by
    intro hz
    apply hp
    rw [prod_eq_zero (f := fun j => f.U (p j) j) (mem_univ i) hz,smul_zero]
  exact ⟨p.symm,fun i => by simpa only [permute,submatrix_apply,id_eq,Equiv.apply_symm_apply] using hn (p.symm i)⟩

/-- If the spectrum is simple, matching nonzero entries of the unitary
matches the charge of each eigenstate with that of its label. -/
lemma commute_of_diagonal {d : ι → ℝ} (hd : Commute A (realDiag d))
    (he : Function.Injective f.E) (hn : ∀ i, f.U i i ≠ 0) :
    Commute f.U (realDiag d) := by
  let C := realDiag d
  have hz {i j : ι} (hij : i ≠ j) : coords f.U C i j = 0 :=
    coords_zero_of_commute f.unit f.diag hd (he.ne hij)
  have ht : f.U * coords f.U C = C * f.U := by
    rw [coords,← Matrix.mul_assoc,← Matrix.mul_assoc,(Unitary.mem_iff.mp f.unit).2,one_mul]
  have hh : coords f.U C = C := by
    ext i j
    by_cases hij : i = j
    · subst j
      have h := congrArg (fun X : Mat ι => X i i) ht
      change (f.U * coords f.U C) i i = (realDiag d * f.U) i i at h
      rw [realDiag,diagonal_mul,Matrix.mul_apply,sum_eq_single_of_mem i (mem_univ _)
        (fun k _ hk => by rw [hz hk,mul_zero]),mul_comm (d i:ℂ)] at h
      rw [mul_left_cancel₀ (hn i) h]
      simp [C,realDiag]
    rw [hz hij]
    simp [C,realDiag,hij]
  rwa [hh] at ht

end Frame

end Spectral

end Mbl.Heisenberg
