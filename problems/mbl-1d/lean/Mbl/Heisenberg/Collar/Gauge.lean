module

public import Mbl.Heisenberg.Preparation.Projector
public import Mathlib.Analysis.Complex.SqrtDeriv

/-!
# An analytic choice of eigenvector normalization

Take one column from the spectral projection belonging to each label,
and normalize it by the square root of the corresponding diagonal entry.
The diagonal entries stay in the right half plane. Using the corresponding
row instead of the adjoint gives a holomorphic expression that agrees
with the adjoint at Hermitian parameters.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Collar

open Matrix Finset Mbl.Memory Spectral
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Mat ι} {e : ι → ℝ} {δ r : ℝ} {U : Set ℂ} {F : ℂ → Mat ι}

def Gaps (e : ι → ℝ) (δ : ℝ) := ∀ i, Separated e {i} δ

abbrev cell (e : ι → ℝ) (A : Mat ι) (i : ι) := projector e {i} A

def root (e : ι → ℝ) (A : Mat ι) (i : ι) := Complex.sqrt (cell e A i i i)

def columns (e : ι → ℝ) (A : Mat ι) : Mat ι :=
  Matrix.of fun i j => cell e A j i j / root e A j

def rows (e : ι → ℝ) (A : Mat ι) : Mat ι :=
  Matrix.of fun i j => cell e A i i j / root e A i

@[simp] lemma columns_apply (e : ι → ℝ) (A : Mat ι) (i j : ι) :
    columns e A i j = cell e A j i j / root e A j := rfl

@[simp] lemma rows_apply (e : ι → ℝ) (A : Mat ι) (i j : ι) :
    rows e A i j = cell e A i i j / root e A i := rfl

lemma root_sq (e : ι → ℝ) (A : Mat ι) (i : ι) :
    root e A i * root e A i = cell e A i i i := by
  rw [← sq,root,Complex.sqrt,← Complex.cpow_mul_nat]
  norm_num

omit [DecidableEq ι] in
lemma dim_one (i : ι) : 1 ≤ dim ι := by
  have : Nonempty ι := ⟨i⟩
  exact_mod_cast Fintype.card_pos (α := ι)

section
variable (h : Small A δ r) (he : Gaps e δ)
include h he

lemma cell_diag (i : ι) : 7/8 ≤ (cell e A i i i).re := by
  have hx := (Complex.abs_re_le_norm _).trans
    ((entry_le_opNorm _ i i).trans (h.projector_close (he i)))
  rw [Matrix.sub_apply,select,diagonal_apply_eq,ite_eq_left (mem_singleton_self _),
    Complex.sub_re,Complex.one_re,abs_le] at hx
  have hr := (le_mul_of_one_le_left h.radius (dim_one i)).trans h.scaled
  change 7/8 ≤ (projector e {i} A i i).re
  linarith

lemma root_lower (i : ι) : 1/2 ≤ ‖root e A i‖ := by
  have hx := (cell_diag h he i).trans (Complex.re_le_norm _)
  rw [← root_sq,norm_mul] at hx
  nlinarith [norm_nonneg (root e A i)]

lemma root_ne (i : ι) : root e A i ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (root_lower h he i))

lemma columns_diag (i : ι) : columns e A i i = root e A i := by
  rw [columns_apply,div_eq_iff (root_ne h he i),root_sq]

lemma entry_bound (i j k : ι) : ‖cell e A k i j / root e A k‖ ≤ 4 := by
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (root_ne h he k))]
  exact (entry_le_opNorm _ _ _).trans
    ((h.projector_norm (he k)).trans (by linarith [root_lower h he k]))

lemma columns_bound : ‖columns e A‖ ≤ dim ι * 4 :=
  norm_le_entries (by norm_num) fun i j => entry_bound h he i j j

lemma rows_bound : ‖rows e A‖ ≤ dim ι * 4 :=
  norm_le_entries (by norm_num) fun i j => entry_bound h he i j i

end

lemma diff_root (hU : IsOpen U) (hf : DifferentiableOn ℂ F U) (he : Gaps e δ)
    (hs : ∀ z ∈ U, Small (F z) δ r) (i : ι) :
    DifferentiableOn ℂ (fun z => root e (F z) i) U := by
  refine Complex.differentiableOn_sqrt.comp (diff_entry
    (diff_projector hU hf (he i) hs) i i) ?_
  exact fun z hz => Complex.mem_slitPlane_iff.mpr
    (Or.inl (lt_of_lt_of_le (by norm_num) (cell_diag (hs z hz) he i)))

lemma diff_columns (hU : IsOpen U) (hf : DifferentiableOn ℂ F U) (he : Gaps e δ)
    (hs : ∀ z ∈ U, Small (F z) δ r) :
    DifferentiableOn ℂ (fun z => columns e (F z)) U := by
  refine diff_matrix fun i j => ?_
  exact (diff_entry (diff_projector hU hf (he j) hs) i j).div (diff_root hU hf he hs j)
    (fun z hz => root_ne (hs z hz) he j)

lemma diff_rows (hU : IsOpen U) (hf : DifferentiableOn ℂ F U) (he : Gaps e δ)
    (hs : ∀ z ∈ U, Small (F z) δ r) :
    DifferentiableOn ℂ (fun z => rows e (F z)) U := by
  refine diff_matrix fun i j => ?_
  exact (diff_entry (diff_projector hU hf (he i) hs) i j).div (diff_root hU hf he hs i)
    (fun z hz => root_ne (hs z hz) he i)

end Mbl.Heisenberg.Collar
