module

public import Mbl.Memory.Bounds

/-!
# Comparing spectral subspaces of finite Hermitian matrices

Every overlap between two eigenvectors is controlled by the operator
norm of the change in the matrix divided by their energy difference.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory
open scoped Matrix.Norms.L2Operator

namespace Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Mat (ι : Type*) := Matrix ι ι ℂ

abbrev dim (ι : Type*) [Fintype ι] : ℝ := Fintype.card ι

variable {A B U : Mat ι} {r : ℝ}

lemma norm_le_entries (hr : 0 ≤ r) (ha : ∀ i j, ‖A i j‖ ≤ r) : ‖A‖ ≤ dim ι * r := by
  have hh : (star A * A).IsHermitian := by
    change star _ = _
    rw [star_mul,star_star]
  have ht : Rows (star A * A) ((dim ι * r)^2) := by
    intro i
    calc
      _ ≤ ∑ _j : ι, ∑ _k : ι, r * r := by
        refine sum_le_sum fun j _ => ?_
        rw [Matrix.mul_apply]
        refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
        rw [star_eq_conjTranspose,conjTranspose_apply,norm_mul,norm_star]
        exact mul_le_mul (ha _ _) (ha _ _) (norm_nonneg _) hr
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,sum_const,card_univ,nsmul_eq_mul]; unfold dim; ring
  have h := ht.opNorm (sq_nonneg _) hh
  rw [CStarRing.norm_star_mul_self,← sq] at h
  exact le_of_sq_le_sq h (by unfold dim; positivity)

lemma trace_le (A : Mat ι) : ‖trace A‖ ≤ dim ι * ‖A‖ := by
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ ‖A‖
    (fun i _ => entry_le_opNorm A i i)).trans_eq ?_)
  rw [card_univ,nsmul_eq_mul]

def select (s : Finset ι) : Mat ι := diagonal (fun i => if i ∈ s then 1 else 0)

lemma select_norm (s : Finset ι) : ‖select s‖ ≤ 1 := by
  rw [select,Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  split <;> simp

omit [Fintype ι] in
lemma select_selfAdjoint (s : Finset ι) : IsSelfAdjoint (select s) := by
  simp [IsSelfAdjoint,select,star_diag]

lemma select_mul_self (s : Finset ι) : select s * select s = select s := by
  rw [select,diagonal_mul_diagonal]
  congr 1
  funext i
  split <;> simp

lemma select_diag (s : Finset ι) (e : ι → ℝ) : Commute (select s) (realDiag e) := by
  simp only [Commute,SemiconjBy,select,realDiag,diagonal_mul_diagonal,mul_comm]

lemma select_trace (s : Finset ι) : trace (select s) = (s.card:ℂ) := by
  simp [select,trace_diagonal,sum_ite_mem]

lemma select_trace_mul (s : Finset ι) (A : Mat ι) :
    trace (select s * A) = ∑ i ∈ s, A i i := by
  simp [select,trace,diagonal_mul,ite_mul,sum_ite_mem]

/-- A unitary matrix together with its ordered list of eigenvalues. The
order may be chosen by unperturbed labels or by continuation from another
matrix. -/
structure Frame (A : Mat ι) where
  U : Mat ι
  E : ι → ℝ
  unit : U ∈ unitary (Mat ι)
  diag : coords U A = realDiag E

namespace Frame

def ofHermitian (h : A.IsHermitian) : Frame A :=
  ⟨h.eigenvectorUnitary,h.eigenvalues,h.eigenvectorUnitary.property,coords_spectral h⟩

def standard (e : ι → ℝ) : Frame (realDiag e) :=
  ⟨1,e,one_mem _,by simp [coords]⟩

variable (f : Frame A) (g : Frame B)

lemma mul : A * f.U = f.U * realDiag f.E := by
  rw [← f.diag,coords,← Matrix.mul_assoc,← Matrix.mul_assoc,(Unitary.mem_iff.mp f.unit).2,one_mul]

lemma star_mul : star f.U * A = realDiag f.E * star f.U := by
  rw [← f.diag,coords,Matrix.mul_assoc,(Unitary.mem_iff.mp f.unit).2,mul_one]

lemma cross (i j : ι) :
    |f.E i-g.E j| * ‖(star f.U * g.U) i j‖ ≤ ‖A-B‖ := by
  have he : star f.U * (A-B) * g.U = realDiag f.E * (star f.U * g.U) -
      (star f.U * g.U) * realDiag g.E := by
    rw [mul_sub,sub_mul,f.star_mul,Matrix.mul_assoc,Matrix.mul_assoc (star f.U) B,g.mul,
      ← Matrix.mul_assoc (star f.U)]
  have h := entry_le_opNorm (star f.U * (A-B) * g.U) i j
  rw [CStarRing.norm_mul_mem_unitary _ g.unit,
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem f.unit),he, Matrix.sub_apply,realDiag,
    realDiag,diagonal_mul,mul_diagonal,mul_comm _ (g.E j:ℂ),← sub_mul,← Complex.ofReal_sub,
    norm_mul,Complex.norm_real,Real.norm_eq_abs] at h
  exact h

def projection (s : Finset ι) := coords (star f.U) (select s)

lemma coord_projection (s : Finset ι) : coords f.U (f.projection s) = select s := by
  simpa only [star_star,projection] using coords_inv (Unitary.star_mem f.unit) (select s)

lemma projection_sq (s : Finset ι) : f.projection s * f.projection s = f.projection s := by
  rw [projection,← coords_mul (Unitary.star_mem f.unit),select_mul_self]

lemma projection_commute (s : Finset ι) : Commute (f.projection s) A := by
  apply coords_injective f.unit
  rw [coords_mul f.unit,coords_mul f.unit,f.coord_projection,f.diag]
  exact (select_diag _ _).eq

lemma projection_trace (s : Finset ι) : trace (f.projection s) = (s.card:ℂ) := by
  rw [projection,coords_trace (Unitary.star_mem f.unit),select_trace]

lemma projection_hermitian (s : Finset ι) : (f.projection s).IsHermitian :=
  coords_hermitian _ (select_selfAdjoint s)

end Frame

end Spectral

end Mbl.Heisenberg
