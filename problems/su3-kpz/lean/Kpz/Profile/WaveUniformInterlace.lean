module

public import Kpz.Profile.WaveUniformColumn
public import Kpz.Profile.WaveUniformDeleted

/-!
# Deletion of columns and compression of the inverse

Suppose that W consists of the columns left after deletion, in
an eigenbasis for the squared inverse stretches D. Then W* D W
is the identity. The orthogonal projection onto the column space
has trace equal to the number of these columns. Its diagonal
weights in the same basis give the inverse Gram trace. Their
deficits sum to exactly the number of columns deleted.
-/

@[expose] public section

noncomputable section

open Matrix Real Set
open scoped ComplexOrder

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {k l j : ℕ} {W : Matrix (Fin k) (Fin l) ℂ} {f : Fin k → ℝ}

def diagSq (f : Fin k → ℝ) := diagonal (fun i => ((f i ^ 2:ℝ):ℂ))

def colSpace (W : Matrix (Fin k) (Fin l) ℂ) := W * (Wᴴ * W)⁻¹ * Wᴴ

lemma left_gram {C : Matrix (Fin l) (Fin k) ℂ} (he : C * W = 1) :
    (Wᴴ * W).PosDef := by
  apply Matrix.PosDef.conjTranspose_mul_self
  intro x y hxy
  simpa only [Matrix.mulVec_mulVec,he,Matrix.one_mulVec] using
    congrArg (fun z => C *ᵥ z) hxy

lemma colSpace_orthogonal (hp : (Wᴴ * W).PosDef) :
    (colSpace W)ᴴ = colSpace W ∧ colSpace W * colSpace W = colSpace W ∧
      trace (colSpace W) = l := by
  have he : IsUnit (Wᴴ * W).det := isUnit_iff_ne_zero.mpr
    ((Matrix.posSemidef_conjTranspose_mul_self W).posDef_iff_det_ne_zero.mp hp)
  refine ⟨?_,?_,?_⟩
  · rw [colSpace,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      hp.isHermitian.inv.eq,Matrix.mul_assoc]
  · unfold colSpace
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ Wᴴ W,Matrix.mul_assoc W (Wᴴ * W)⁻¹ (Wᴴ * W),
      Matrix.nonsing_inv_mul _ he,Matrix.mul_one]
  rw [colSpace,trace_mul_comm,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ he,
    trace_one,Fintype.card_fin]

lemma colSpace_weight (hp : (Wᴴ * W).PosDef) (i : Fin k) :
    ((colSpace W) i i).re ∈ Icc (0:ℝ) 1 := by
  obtain ⟨ha,hb,_⟩ := colSpace_orthogonal hp
  have hlo := gram_diagonal (colSpace W) i
  rw [ha,hb] at hlo
  have hhi := gram_diagonal (1-colSpace W) i
  have he : (1-colSpace W)ᴴ * (1-colSpace W) = 1-colSpace W := by
    rw [conjTranspose_sub,conjTranspose_one,ha,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub,Matrix.mul_one,hb,sub_self,sub_zero]
  rw [he,Matrix.sub_apply,Matrix.one_apply_eq,Complex.sub_re,Complex.one_re] at hhi
  exact ⟨hlo.symm ▸ Finset.sum_nonneg (fun _ _ => sq_nonneg _),
    sub_nonneg.mp (hhi.symm ▸ Finset.sum_nonneg (fun _ _ => sq_nonneg _))⟩

lemma colSpace_weighted (he : Wᴴ * diagSq f * W = 1) :
    ∑ i, f i^2 * ((colSpace W) i i).re = (trace ((Wᴴ * W)⁻¹)).re := by
  have hh : trace (diagSq f * colSpace W) = trace ((Wᴴ * W)⁻¹) := by
    rw [colSpace,← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,he,
      Matrix.one_mul]
  rw [← hh,trace,diagSq,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply,diagonal_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

private lemma hit_discount {x u w : ℝ} (hu : 1 ≤ u) (hw : w ∈ Icc (0:ℝ) 1) :
    (Groups.hit u x - (1 - w)) * u^2 ≤ x^2 * w := by
  unfold Groups.hit
  split_ifs with h
  · rw [sub_sub_cancel,mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) h.le 2) hw.1
  exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (sub_nonneg.mpr hw.2))
    (sq_nonneg _)).trans (mul_nonneg (sq_nonneg _) hw.1)

theorem colSpace_count (he : Wᴴ * diagSq f * W = 1) (hk : l+j = k) {u : ℝ} (hu : 1 ≤ u) :
    ((∑ i, Groups.hit u (f i)) - j) * u^2 ≤ (trace ((Wᴴ * W)⁻¹)).re := by
  have hp := left_gram he
  have htr : ∑ i, ((colSpace W) i i).re = (l:ℝ) := by
    simpa only [trace,diag_apply,Complex.re_sum,Complex.natCast_re] using
      congrArg Complex.re (colSpace_orthogonal hp).2.2
  have h₁ : ∑ i, (1 - ((colSpace W) i i).re) = (j:ℝ) := by
    rw [Finset.sum_sub_distrib,htr,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,← hk,Nat.cast_add,add_sub_cancel_left]
  rw [← colSpace_weighted he,← h₁,← Finset.sum_sub_distrib,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => hit_discount hu (colSpace_weight hp i)

end Kpz.Profile.UniformColour.Certificate.Angular
