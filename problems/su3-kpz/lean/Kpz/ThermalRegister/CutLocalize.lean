import Kpz.ThermalRegister.CutModular
import Kpz.ThermalRegister.CutSlice

/-!
# Restricting an arbitrary half test to a finite interval

A test is projected in the split Gibbs norm. In the cut norm, the
error against a local input sees only the tail of the insertion
between the two states, bounded as a right multiplier.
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

def sliceCost :=
  splitPrice η β B * splitCost η β B ^ 2 *
    (modularPrice η β (β/2) (B+2*‖η.h‖) q * q)

lemma sliceCost_pos (hq : 0 < q) : 0 < sliceCost η β B q :=
  mul_pos (mul_pos (splitPrice_pos _ _ _) (pow_pos (splitCost_pos _ _ _) _))
    (mul_pos (modularPrice_pos _ _ _ _ _) hq)

end Auxiliary

namespace Train

variable [NeZero d] [Nonempty α] {η : Bond d}
    {T : Train η R} (β : ℝ) {r : ℕ} {B q : ℝ}

lemma FixedEnds.insertion_local (h : T.FixedEnds) (hB : T.B ≤ B)
    (hq : 2 ≤ q) (hr : 1 ≤ r) (hrn : r ≤ edges n) :
    ∃ Y : Joint α d (edges n+1), Middle n r Y ∧
      ‖imaginary (splitFree η α n) (β/2) (T.insertion β n - Y)‖ ≤
        modularPrice η β (β/2) (B+2*‖η.h‖) q * q * (1/q)^r := by
  let F := free η α (edges n)
  let X := T.centre n - F
  let Y := splitFree η α n - F
  have hx := h.centre_support n
  have hY : Y = -bridgeBond η α n := by unfold Y F; rw [free_split]; abel
  have hy : Middle n 1 Y := by
    rw [hY]
    intro b i hi a c
    rw [Matrix.neg_mul,Matrix.mul_neg,bridgeBond_middle η n b i hi a c]
  have hy' : ‖Y‖ ≤ B + 2*‖η.h‖ := by
    rw [hY,norm_neg]
    exact (bridgeBond_norm η n).trans (by
      have hb := (T.local_term 0 true).nonneg
      linarith [norm_nonneg η.h])
  have he := hx.1.ratio_imag_tail η β (β/2) hy
    (hx.2.trans (add_le_add_left hB _)) hy' hq hr hrn
  let Z := ratio η (centreSite n) X Y β r
  refine ⟨Z,(hx.1.weaken hr).ratio η β (hy.weaken hr),?_⟩
  have hf : ratio η (centreSite n) X Y β (edges n) = T.insertion β n := by
    rw [ratio,patch_full,patch_full]
    change weight (F + (T.centre n - F)) β * weight (F + (splitFree η α n - F)) (-β) = _
    rw [add_sub_cancel,add_sub_cancel]
    rfl
  rw [← hf]
  exact he

lemma right_weight (T : Train η R) (n : ℕ) (A : Joint α d (edges n+1)) :
    gibbs (T.centre n) β A =
      gibbs (T.centre n) β (relative (T.centre n) (splitFree η α n) β) *
        gibbs (splitFree η α n) β (A * T.insertion β n) := by
  rw [left_weight β (splitFree η α n) (T.centre n) (splitFree_herm _ _) (T.centre_herm _) A]
  refine congrArg (fun z : ℂ => gibbs (T.centre n) β (relative (T.centre n) (splitFree η α n) β) * z) ?_
  rw [insertion,Auxiliary.insertion,gibbs,gibbs,← Matrix.mul_assoc,relative_mul,
    ← Matrix.mul_assoc A _ (weight _ (-β)),← Matrix.mul_assoc (weight _ β) _ (weight _ (-β)),
    Matrix.trace_mul_comm _ (weight _ (-β)),← Matrix.mul_assoc,weight_neg_mul,Matrix.one_mul,
    Matrix.trace_mul_comm]

set_option maxHeartbeats 600000 in
lemma FixedEnds.half_localize (h : T.FixedEnds) (hB : T.B ≤ B)
    (hq : 2 ≤ q) (hr : 1 ≤ r) (hrn : r ≤ edges n)
    {b : Bool} {A X : Joint α d (edges n+1)} (hx : Middle n r X) (ha : Half b (n+2) A) :
    ∃ D ∈ localHalf α d b n r,
      T.rms β n D ≤ splitCost η β B ^ 2 * T.rms β n A ∧
      ‖gibbs (T.centre n) β (Aᴴ * X) - gibbs (T.centre n) β (Dᴴ * X)‖ ≤
        sliceCost η β B q * (1/q)^r * T.rms β n A * T.rms β n X := by
  obtain ⟨D,hD,hd,he,ho⟩ := ha.slice η β r
  obtain ⟨Y,hY,hy⟩ := h.insertion_local β hB hq hr hrn
  have hc := splitCost_pos η β B
  have hp := splitPrice_pos η β B
  have hq' : 0 < q := by linarith
  have hm := modularPrice_pos η β (β/2) (B+2*‖η.h‖) q
  have hu (M : Joint α d (edges n+1)) :
      thermalNorm (splitFree η α n) β M ≤ splitCost η β B * T.rms β n M :=
    (T.rms_to_split β n M).trans (mul_le_mul_of_nonneg_right (splitCost_mono _ _ hB)
      (T.rms_nonneg _ _ _))
  refine ⟨D,hD,?_,?_⟩
  · rw [pow_two,mul_assoc]
    exact (T.split_to_rms β n D).trans (mul_le_mul (splitCost_mono _ _ hB)
      (hd.trans (hu A)) (thermalNorm_nonneg _ _ _) hc.le)
  rw [← gibbs_sub,← Matrix.sub_mul,← conjTranspose_sub,right_weight,
    Matrix.mul_assoc,← sub_zero (gibbs (splitFree η α n) β ((A-D)ᴴ * (X * T.insertion β n))),
    ← ho _ (hx.mul hY),← gibbs_sub,← Matrix.mul_sub,← Matrix.mul_sub,norm_mul]
  have h₁ := (norm_gibbs_le (T.centre n) (relative (T.centre n) (splitFree η α n) β) β
    (T.centre_herm n)).trans
    ((T.split_ratios β n).forward.trans (splitPrice_mono _ _ hB))
  have h₂ := thermalNorm_right (splitFree η α n) β X (T.insertion β n-Y) (splitFree_herm _ _)
  have ha' := T.rms_nonneg β n A
  have hx' := T.rms_nonneg β n X
  refine (mul_le_mul h₁ (thermalNorm_pair (splitFree η α n) β (A-D)
    (X * (T.insertion β n - Y)) (splitFree_herm _ _))
    (norm_nonneg _) hp.le).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (he.trans (hu A)) (h₂.trans
    (mul_le_mul hy (hu X) (thermalNorm_nonneg _ _ _) (by positivity)))
    (thermalNorm_nonneg _ _ _) (by positivity)) hp.le).trans ?_
  exact le_of_eq (by unfold sliceCost; ring)

end Train
end Kpz.ThermalTransport
