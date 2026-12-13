module

public import Quench.Matrices.GramFieldWord

/-!
# Inserting a complex block into a positive spatial transfer
-/

@[expose] public section
noncomputable section

open Filter Topology
namespace Quench.Heat

open Finset Matrix
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X] {A : Matrix X X ℝ} {W : Matrix X X ℂ}
    {m l k n : ℕ} {r : ℝ}


/-- Closed partition ratio after replacing a block of length `m` by `W`. -/
def blockRatio (A : Matrix X X ℝ) (W : Matrix X X ℂ) (m l : ℕ) :=
  trace (W * (A ^ l).map Complex.ofReal) / ((trace (A ^ (m + l)) : ℝ) : ℂ)

omit [DecidableEq X] in
theorem block_total (W : Matrix X X ℂ) :
    ‖trace (W * Wᴴ)‖ = ∑ p : X × X, ‖W p.1 p.2‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  have h : 0 ≤ ∑ i, ∑ j, ‖W i j‖ ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.norm_of_nonneg h, ← Complex.norm_real]
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
    Complex.mul_conj,Complex.ofReal_sum,Complex.sq_norm]

namespace Peak

variable (P : Peak A)

def blockEntry (W : Matrix X X ℂ) (i : X) :=
  ∑ p : X × X, W p.1 p.2 * (P.vector i p.2 * P.vector i p.1 : ℝ)

theorem block_entry_le (W : Matrix X X ℂ) (i : X) :
    ‖P.blockEntry W i‖ ≤ Real.sqrt ‖trace (W * Wᴴ)‖ := by
  unfold blockEntry
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hh := sum_mul_sq_le_sq_mul_sq (univ : Finset (X × X))
    (fun p => ‖W p.1 p.2‖) (fun p => |P.vector i p.2 * P.vector i p.1|)
  have he : (∑ p : X × X, |P.vector i p.2 * P.vector i p.1| ^ 2) = 1 := by
    rw [Fintype.sum_prod_type]
    have hv : (∑ j, P.vector i j ^ 2) = 1 := by simpa only [sq,dotProduct] using P.gram.norm i
    simp only [sq_abs, mul_pow, ← sum_mul, hv, one_mul]
  rw [he,mul_one, ← block_total] at hh
  simp only [abs_mul] at hh
  exact Real.le_sqrt_of_sq_le hh

theorem block_trace (W : Matrix X X ℂ) (l : ℕ) :
    trace (W * (P.normalized ^ l).map Complex.ofReal) =
      ∑ i, (P.ratio i ^ l : ℝ) * P.blockEntry W i := by
  have he : (P.normalized ^ l : Matrix X X ℝ) =
      ∑ i, (P.ratio i ^ l) • vecMulVec (P.vector i) (P.vector i) := by
    conv_lhs => rw [← mul_one (P.normalized ^ l), ← P.gram.resolution]
    rw [Matrix.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_vecMulVec, eigen_power (P.eigen i)]
    ext a b
    simp only [vecMulVec_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [he]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Matrix.map_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, Complex.ofReal_sum,
    mul_sum, blockEntry, Fintype.sum_prod_type]
  rw [sum_comm (s := univ) (t := univ) (f := fun i j => ∑ x,
    (P.ratio i ^ l : ℝ) * (W j x * (P.vector i x * P.vector i j : ℝ)))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  push_cast
  ring

theorem block_exterior (W : Matrix X X ℂ) (l : ℕ) :
    ‖trace (W * (P.normalized ^ l).map Complex.ofReal) - P.blockEntry W P.index‖ ≤
      P.excess l * Real.sqrt ‖trace (W * Wᴴ)‖ := by
  rw [P.block_trace, ← add_sum_erase _ _ (mem_univ P.index), P.ratio_high,
    one_pow,Complex.ofReal_one, one_mul,add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  rw [excess,sum_mul]
  refine sum_le_sum fun i _ => ?_
  have hp := pow_nonneg (P.ratio_nonneg i) l
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (P.block_entry_le W i) hp

end Peak

end Quench.Heat
end
