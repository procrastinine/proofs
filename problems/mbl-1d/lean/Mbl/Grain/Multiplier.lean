module

public import Mbl.Memory.Trace

/-!
# A Schur multiplier with repeated column types

Partition the columns of a matrix by labels. Multiplying entry (i,j)
by a number depending only on i and the label of j costs at most the
largest row ℓ² norm on the label set, independently of all multiplicities.
-/

@[expose] public section

noncomputable section

namespace Mbl.Grain

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]

def piece (g : ι → κ) (x : EuclideanSpace ℂ ι) (k : κ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun j => if g j = k then x.ofLp j else 0

omit [DecidableEq ι] in
lemma piece_mass (g : ι → κ) (x : EuclideanSpace ℂ ι)
    {s : Finset κ} (hg : ∀ j, g j ∈ s) :
    ∑ k ∈ s, ‖piece g x k‖^2 = ‖x‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq, piece]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [apply_ite, hg i]

omit [DecidableEq ι] in
lemma weighted_components (Z Y : Matrix ι ι ℂ) (g : ι → κ)
    {s : Finset κ} (hg : ∀ j, g j ∈ s) (f : ι → κ → ℂ)
    (h : ∀ i j, Y i j = f i (g j) * Z i j)
    (x : EuclideanSpace ℂ ι) (i : ι) :
    (Y *ᵥ x.ofLp) i = ∑ k ∈ s, f i k * (Z *ᵥ (piece g x k).ofLp) i := by
  simp only [mulVec, dotProduct, piece, WithLp.ofLp_toLp, Finset.mul_sum]
  rw [Finset.sum_comm (s := s)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [h, mul_ite, hg j, mul_assoc]

/-- Operator norm bound with no factor for the size of any block. -/
theorem schur_by_columns {Z Y : Matrix ι ι ℂ} (g : ι → κ)
    {s : Finset κ} (hg : ∀ j, g j ∈ s) (f : ι → κ → ℂ)
    (h : ∀ i j, Y i j = f i (g j) * Z i j)
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ i, ∑ k ∈ s, ‖f i k‖^2 ≤ M^2) :
    ‖Y‖ ≤ M * ‖Z‖ := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  have he (i) : ‖(toEuclideanCLM (𝕜 := ℂ) (n := ι) Y x).ofLp i‖^2 ≤
      M^2 * ∑ k ∈ s, ‖(toEuclideanCLM (𝕜 := ℂ) (n := ι) Z (piece g x k)).ofLp i‖^2 := by
    rw [ofLp_toEuclideanCLM, weighted_components Z Y g hg f h]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simp only [norm_mul, ofLp_toEuclideanCLM]
    refine (Finset.sum_mul_sq_le_sq_mul_sq s (fun k => ‖f i k‖)
      (fun k => ‖(Z *ᵥ (piece g x k).ofLp) i‖)).trans ?_
    exact mul_le_mul_of_nonneg_right (hf i) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [EuclideanSpace.norm_sq_eq]
  refine (Finset.sum_le_sum (fun i _ => he i)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [← EuclideanSpace.norm_sq_eq]
  have hb (k : κ) : ‖toEuclideanCLM (𝕜 := ℂ) (n := ι) Z (piece g x k)‖^2 ≤ ‖Z‖^2 * ‖piece g x k‖^2 := by
    rw [← mul_pow, ← l2_opNorm_toEuclideanCLM]
    exact pow_le_pow_left₀ (norm_nonneg _) ((toEuclideanCLM (𝕜 := ℂ) (n := ι) Z).le_opNorm _) 2
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := s) (fun k _ => hb k))
    (sq_nonneg M)).trans_eq ?_
  rw [← Finset.mul_sum, piece_mass g x hg, mul_pow, mul_pow, mul_assoc]

end Mbl.Grain
