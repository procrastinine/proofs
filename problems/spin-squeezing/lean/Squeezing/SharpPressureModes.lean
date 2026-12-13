module

public import Squeezing.SharpPressureBilinear

@[expose] public section

/-!
# Spatial eigenvectors as spin modes

The columns of a real unitary matrix form a frame with Bessel
constant one. A nonzero eigenvalue of a centered interaction has a
centered eigenvector. The absolute row bound controls its magnitude.
-/

noncomputable section
namespace Squeezing.SharpPressure

open GraphEnergy
open Finset hiding diag
open scoped Matrix

variable {N : ℕ} {T : Mat N} {D : ℝ}

def column (U : unitary (Mat N)) (k i : Fin N) := U.val i k

theorem columns_unit (U : unitary (Mat N)) (k : Fin N) :
    ∑ i, (column U k i)^2 = 1 := by
  have hh := congrArg (fun A : Mat N => A k k) (Unitary.mem_iff.mp U.property).1
  simpa only [Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
    star_trivial,Matrix.one_apply_eq,column,sq] using hh

theorem columns_frame (U : unitary (Mat N)) : Sharp.Frame (column U) 1 := by
  refine ⟨columns_unit U,fun x => le_of_eq ?_⟩
  have hh : (U.valᵀ.mulVec x) ⬝ᵥ (U.valᵀ.mulVec x) = x ⬝ᵥ x := by
    have he := (Unitary.mem_iff.mp U.property).2
    rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] at he
    nth_rw 1 [Matrix.mulVec_transpose U.val x]
    rw [←Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,he,Matrix.one_mulVec]
  simpa only [one_mul,sq,dotProduct,Matrix.mulVec,Matrix.transpose_apply,column] using hh

theorem columns_spectral (U : unitary (Mat N)) (d : Fin N → ℝ) :
    spectral U d = ∑ k, d k • Matrix.vecMulVec (column U k) (column U k) := by
  ext i j
  rw [spectral,Unitary.conjStarAlgAut_apply,Matrix.mul_apply,Matrix.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
    star_trivial,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,column,column]
  ring

theorem columns_level (U : unitary (Mat N)) (d : Fin N → ℝ) (k i : Fin N) :
    ∑ j, spectral U d i j * column U k j = d k * column U k i := by
  have hh : spectral U d * U.val = U.val * Matrix.diagonal d := by
    rw [spectral,Unitary.conjStarAlgAut_apply,mul_assoc (U.val * _),
      (Unitary.mem_iff.mp U.property).1,mul_one]
  rw [column,mul_comm,←Matrix.mul_diagonal d U.val i k,←hh,Matrix.mul_apply]
  rfl

theorem centered_eigen {v : Fin N → ℝ} {r : ℝ} (hs : T.IsSymm)
    (hc : ∀ i, ∑ j, T i j = 0) (hr : r ≠ 0)
    (he : ∀ i, ∑ j, T i j * v j = r*v i) : ∑ j, v j = 0 := by
  apply (mul_eq_zero.mp (show r*(∑ j, v j) = 0 from ?_)).resolve_left hr
  simp_rw [Finset.mul_sum,←he]
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  rw [←sum_mul]
  have hh := sum_congr (s₁:=univ) rfl fun i _ => hs.apply j i
  rw [hh,hc,zero_mul]

theorem bounded_eigen {v : Fin N → ℝ} {r : ℝ} (hv : ∑ i, v i^2 = 1)
    (hb : ∀ i, ∑ j, |T i j| ≤ D)
    (he : ∀ i, ∑ j, T i j * v j = r*v i) : |r| ≤ D := by
  obtain ⟨j,hj⟩ : ∃ j, 0 < |v j| := by
    by_contra! hf
    have hz (i : Fin N) : v i = 0 := abs_nonpos_iff.mp (hf i)
    simp [hz] at hv
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => |v j|) ⟨j,mem_univ _⟩
  apply le_of_mul_le_mul_right _ (hj.trans_le (hi j (mem_univ _)))
  rw [←abs_mul,←he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (hb i) (abs_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hi k (mem_univ _)) (abs_nonneg _)

end Squeezing.SharpPressure
