import Kpz.Fluctuation.Regularization

/-!
# Recovering products from estimates of individual entries

A collection of matrices can be regarded as a single block row.
The matrix of all pairwise products is its Gram matrix. If a
prediction captures a fraction of the row in mean square, then a
regularized projection onto its range captures at least the square
of that fraction for the Gram matrix, up to the regularization error.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]

open scoped ComplexOrder

namespace Estimate

variable {ι : Type} [Fintype ι]

def pair (A B : ι → Mat α) := ∑ i, A i * (B i)ᴴ

def model (F : ι → Mat α) (ε : ℝ) (i j : ι) :=
  (F i)ᴴ * weight (pair F F) ε * F j

omit [Nonempty α] [DecidableEq α] in
lemma pair_adj (A B : ι → Mat α) : (pair A B)ᴴ = pair B A := by
  simp only [pair,conjTranspose_sum,conjTranspose_mul,conjTranspose_conjTranspose]

omit [Nonempty α] [DecidableEq α] in
lemma pair_pos (F : ι → Mat α) : (pair F F).PosSemidef :=
  posSemidef_sum _ fun i _ => posSemidef_self_mul_conjTranspose (F i)

omit [Nonempty α] in
lemma pair_distance (A B : ι → Mat α) :
    ∑ i, ms (A i - B i) =
      (ntr (pair A A)).re + (ntr (pair B B)).re - 2*(ntr (pair A B)).re := by
  simp only [pair,ntr_sum,Complex.re_sum,Finset.mul_sum,← sum_add_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [show ms (A i - B i) = ms (B i - A i) by
        rw [← neg_sub,ms,conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg,ms],
    ms_sub,ms,ms,ntr_mul_comm (B i)ᴴ,ntr_mul_comm (A i)ᴴ,ntr_mul_comm (B i)ᴴ,add_comm]

omit [Nonempty α] in
lemma pair_gram (A B : ι → Mat α) (L R : Mat α) :
    (∑ i, ∑ j, ntr (((A i)ᴴ * L * A j)ᴴ * ((B i)ᴴ * R * B j))) =
      ntr (Lᴴ * pair A B * R * (pair A B)ᴴ) := by
  rw [pair_adj,pair,pair]
  simp only [Finset.mul_sum,Finset.sum_mul,ntr_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [ntr_mul_comm (A i)ᴴ]
  simp only [Matrix.mul_assoc]

variable {ε : ℝ}

theorem model_energy (F : ι → Mat α) (he : 0 < ε) :
    (∑ i, ∑ j, ms (model F ε i j)) ≤ 1 := by
  simp only [model,ms,← Complex.re_sum,pair_gram,adj (pair_pos F) he,pair_adj]
  exact energy (pair_pos F) he

theorem model_overlap (A F : ι → Mat α) (he : 0 < ε) :
    (ntr (pair A A)).re - (∑ i, ms (A i-F i)) - ε ≤
      ∑ i, ∑ j, (ntr (((A i)ᴴ * A j)ᴴ * model F ε i j)).re := by
  have h := pair_gram A F 1 (weight (pair F F) ε)
  simp only [Matrix.mul_one,conjTranspose_one,Matrix.one_mul] at h
  simp only [model,← Complex.re_sum,h,pair_distance]
  linarith [overlap (pair_pos F) he (pair A F)]

end Estimate
end Kpz.Fluctuation
