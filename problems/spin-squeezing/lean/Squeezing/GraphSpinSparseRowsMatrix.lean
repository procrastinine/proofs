module

public import Squeezing.GraphSpinSparseRowsError

@[expose] public section

/-!
# Removal of the constant mode and operator bounds for signed couplings
-/

noncomputable section
namespace Squeezing.GraphSpin.Sparse
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Finset
open scoped InnerProductSpace

variable {N : ℕ} {B X Z : Mat N} {C η q : ℝ}

variable {J Jz D b : ℝ}

def total (X Z : Mat N) : Mat N := Matrix.of fun i j => |X i j|+|Z i j|

def centered (B : Mat N) (J : ℝ) := B - J • GraphEnergy.uniform N

def width (C J Jz : ℝ) := C + |J| + |Jz|

theorem width_pos (hc : 0 < C) (J Jz : ℝ) : 0 < width C J Jz := by
  rw [width]
  positivity

theorem centered_symm (h : B.IsSymm) (J : ℝ) : (centered B J).IsSymm :=
  h.sub ((uniform_symm N).smul J)

theorem centered_rows (h : ∀ i, ∑ j, B i j = J) (hn : 0 < N) :
    ∀ i, ∑ j, centered B J i j = 0 := by
  intro i
  simp only [centered,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,sum_sub_distrib,
    ←mul_sum,h,uniform_rows hn,mul_one,sub_self]

theorem centered_hollow (J : ℝ) (h : ∀ i, B i i = 0) (i : Fin N) :
    centered B J i i = -(J*(N:ℝ)⁻¹) := by
  simp [centered,Matrix.smul_apply,h,uniform_apply]

theorem centered_diag (J : ℝ) (h : ∀ i, B i i = 0) (hn : 0 < N) :
    GraphEnergy.diag (centered B J) = |J| := by
  simp only [GraphEnergy.diag,centered_hollow J h,abs_neg,abs_mul,
    abs_of_nonneg (by positivity : (0:ℝ)≤(N:ℝ)⁻¹),sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  have := Nat.cast_pos (α:=ℝ) |>.mpr hn
  field_simp

namespace Rows

theorem pair (hx : Rows X C η) (hz : Rows Z D η) : Rows (total X Z) (C+D) η := by
  intro i I
  have ht (j) : |total X Z i j| = |X i j|+|Z i j| :=
    abs_of_nonneg (add_nonneg (abs_nonneg (X i j)) (abs_nonneg (Z i j)))
  simp only [ht,sum_add_distrib,add_mul]
  exact add_le_add (hx i I) (hz i I)

theorem left (h : Rows (total X Z) C η) : Rows X C η := by
  intro i I
  refine (sum_le_sum fun j _ => ?_).trans (h i I)
  exact (le_add_of_nonneg_right (abs_nonneg (Z i j))).trans (le_abs_self _)

theorem right (h : Rows (total X Z) C η) : Rows Z C η := by
  intro i I
  refine (sum_le_sum fun j _ => ?_).trans (h i I)
  exact (le_add_of_nonneg_left (abs_nonneg (X i j))).trans (le_abs_self _)

theorem scale (h : Rows B C η) (a : ℝ) : Rows (a • B) (|a| * C) η := by
  intro i I
  simp only [Matrix.smul_apply,smul_eq_mul,abs_mul,←mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i I) (abs_nonneg a)

theorem both (h : Rows (total X Z) C η) (J Jz : ℝ) (hη : 0 ≤ η) (hu : η ≤ 1) :
    Rows (centered X J) (width C J Jz) η ∧ Rows (centered Z Jz) (width C J Jz) η := by
  refine ⟨(h.left.center J hη hu).enlarge (le_add_of_nonneg_right (abs_nonneg Jz)),
    (h.right.center Jz hη hu).enlarge ?_⟩
  exact add_le_add_left (le_add_of_nonneg_right (abs_nonneg J)) _

theorem absolute (h : Rows B C η) (hn : 0 < N) (i : Fin N) :
    ∑ j, |B i j| ≤ C := by
  simpa only [card_univ,Fintype.card_fin,div_self (by positivity : (N:ℝ) ≠ 0),
    Real.one_rpow,mul_one] using h i univ

private theorem schur (hs : B.IsSymm) (h : ∀ i, ∑ j, |B i j| ≤ C) :
    (C • (1:Mat N) - B).PosSemidef := by
  let U : Mat N := Matrix.of fun i j => |B i j| + if i=j then C-∑ k, |B i k| else 0
  have hu : U.IsSymm := by
    apply Matrix.ext
    intro i j
    by_cases hi : i = j
    · subst i; rfl
    simp only [U,Matrix.transpose_apply,Matrix.of_apply,ite_eq_right hi,ite_eq_right (Ne.symm hi),
      hs.apply i j]
  have hr (i) : ∑ j, U i j = C := by
    simp [U,sum_add_distrib]
  apply matrix_comparison hs hu hr
  intro v i j
  have hh : |B i j| ≤ U i j := by
    refine le_add_of_nonneg_right ?_
    split
    · exact sub_nonneg.mpr (h i)
    exact le_rfl
  refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh
    (by positivity : 0 ≤ v i^2+v j^2)) (by norm_num : (0:ℝ)≤2))
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul]
  have hp := mul_nonneg (abs_nonneg (B i j)) (sq_nonneg (|v i|-|v j|))
  rw [sub_sq,sq_abs,sq_abs] at hp
  linarith only [hp]

theorem bounded (h : Rows B C η) (hn : 0 < N) (hs : Upper B b) : Bounded B C := by
  have ht := h.absolute hn
  refine ⟨⟨hs.symm,hs.center,schur hs.symm ht⟩,hs.symm.neg,?_,schur hs.symm.neg ?_⟩
  · intro i
    simp only [Matrix.neg_apply,sum_neg_distrib,hs.center,neg_zero]
  intro i
  simpa only [Matrix.neg_apply,abs_neg] using ht i

end Rows

end Squeezing.GraphSpin.Sparse
