import Kpz.ThermalRegister.CutBoxInsertion
import Kpz.ThermalRegister.RelativeBias

/-!
# Right multiplication by the central Gibbs insertion

At full radius its norm as a right multiplier is bounded by a product of
two relative weights at half the inverse temperature. The imaginary-time
tail estimate transfers this bound to every central truncation.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

variable [NeZero d] (η : Bond d) (β B q : ℝ)

def tailPrice := modularPrice η β (β/2) (B+2*‖η.h‖) q * q

lemma tailPrice_pos (hq : 0 < q) : 0 < tailPrice η β B q :=
  mul_pos (modularPrice_pos _ _ _ _ _) hq

def truncPrice := tailPrice η β B q + freePrice η (β/2) B ^ 2

lemma truncPrice_pos (hq : 0 < q) : 0 < truncPrice η β B q :=
  add_pos_of_pos_of_nonneg (tailPrice_pos _ _ _ _ hq) (sq_nonneg _)

end Auxiliary

namespace Train

variable [NeZero d] [Nonempty α] {η : Bond d} {T : Train η R} (β : ℝ) {B q : ℝ}

lemma FixedEnds.box_tail (h : T.FixedEnds) (hB : T.B ≤ B)
    (hq : 2 ≤ q) (hl : 1 ≤ l) (hn : l ≤ n) :
    ‖imaginary (free η α (edges n)) (β/2)
      (T.boxInsertion β n (edges n) - T.boxInsertion β n l)‖ ≤
      tailPrice η β B q * (1/q)^l := by
  have hx := h.centre_support n
  have hy : Middle (d:=d) n 1 (0 : Joint α d (edges n+1)) := by
    intro _ _ _ _ _
    rw [Matrix.mul_zero,Matrix.zero_mul]
  have hz : ‖(0 : Joint α d (edges n+1))‖ ≤ B + 2 * ‖η.h‖ := by
    rw [norm_zero]
    exact add_nonneg ((T.local_term 0 false).nonneg.trans hB) (by positivity)
  rw [free,HZ_all]
  exact hx.1.ratio_imag_tail_on η β (β/2) univ hy (hx.2.trans (add_le_add_left hB _))
    hz hq hl (by unfold edges; omega)

lemma box_full_norm (T : Train η R) (hB : T.B ≤ B) (n : ℕ) :
    ‖imaginary (free η α (edges n)) (β/2) (T.boxInsertion β n (edges n))‖ ≤
      freePrice η (β/2) B ^ 2 := by
  let F := free η α (edges n)
  let D := relative F (T.centre n) (β/2)
  have hf : Fᴴ = F := free_herm _
  have hk := T.centre_herm n
  have he : imaginary F (β/2) (T.boxInsertion β n (edges n)) = D * Dᴴ := by
    have hr := relative_square F (T.centre n) β hf hk
    rw [conjTranspose_sub,conjTranspose_one,imaginary,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.mul_one,weight_neg_mul,sub_left_inj] at hr
    rw [boxInsertion_full,← weight_conjTranspose _ β hk,← weight_conjTranspose _ (-β) hf,
      ← conjTranspose_mul]
    exact hr
  change ‖imaginary F _ _‖ ≤ _
  rw [he,pow_two]
  have hd : ‖D‖ ≤ _ := (T.free_ratios (β/2) hB n).backward
  exact (norm_mul_le _ _).trans (mul_le_mul hd
    ((Matrix.l2_opNorm_conjTranspose _).le.trans hd) (norm_nonneg _) (freePrice_pos _ _ _).le)

lemma FixedEnds.box_truncated_norm (h : T.FixedEnds) (hB : T.B ≤ B)
    (hq : 2 ≤ q) (hl : 1 ≤ l) (hn : l ≤ n) :
    ‖imaginary (free η α (edges n)) (β/2) (T.boxInsertion β n l)‖ ≤
      truncPrice η β B q := by
  have ht := h.box_tail β hB hq hl hn
  rw [imaginary,Matrix.mul_sub,Matrix.sub_mul,norm_sub_rev] at ht
  have hp : 0 < q := by linarith
  have hs : (1/q)^l ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one hp).mpr (by linarith))
  refine (norm_le_norm_sub_add _ _).trans (add_le_add
    (ht.trans (mul_le_of_le_one_right (tailPrice_pos _ _ _ _ hp).le hs))
    (T.box_full_norm β hB n))

end Train
end Kpz.ThermalTransport
