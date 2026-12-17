import Kpz.YangianRange.BracketDefect
import Kpz.YangianRange.BondVariation

/-!
# Vanishing marginals of the bracket defect

A scalar spin slice for the larger Lie algebra acts by the same
scalar on the smaller one. The two bracket contractions therefore
cancel, and interchanging the legs gives the other marginal.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

namespace Tensor

variable {H : LieAlg n} {W : Rep H (Fin d)} {A : One d} {h : Two d} {b : ℂ}

open Kpz.ThermalVertex

omit [NeZero d] in
lemma slice_spin (hb : Slice W h b) (ha : A ∈ lieImage W) : slice h A = b • A := by
  obtain ⟨v,rfl⟩ := ha
  rw [Rep.lc_apply,map_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_smul,hb,smul_comm]

omit [NeZero d] in
lemma tr_variation (hi : lieImage V ≤ lieImage W) (hb : Slice W h b) (ha : A ∈ lieImage V) :
    trL (adM h (oriented V A)) = -(b • (G.Cadj:ℂ) • A) := by
  rw [oriented_apply,coupling_ad,map_sum,trL_sum]
  have he (i : Fin N) : trL (adM h (adM (V.T i) A ⊗ₖ V.T i)) =
      -(b • adM (V.T i) (adM (V.T i) A)) := by
    rw [slice_ad,slice_spin hb (hi (lieImage_ad (spin_mem V i) ha)),
      ad_smul_left,ad_skew _ (V.T i),smul_neg]
  simp only [he,Finset.sum_neg_distrib,← Finset.smul_sum,casimir ha]

omit [NeZero d] in
lemma flip_oriented (ha : A ∈ lieImage V) :
    Yangian.flip (oriented V A) = -oriented V A := by
  obtain ⟨v,rfl⟩ := ha
  have hz := ad_eq_zero ((coupling_invariant V).onSite_lc v)
  rw [total_apply,map_add,add_comm] at hz
  rw [oriented_apply,flip_ad,flip_coupling,flip_kron,eq_neg_of_add_eq_zero_left hz]

theorem residual_full (hi : lieImage V ≤ lieImage W) (hb : Slice W h b)
    (hf : Yangian.flip h = h) (ha : A ∈ lieImage V) :
    Full (toCfg (adM h (residual V W A))) := by
  have hl : trL (adM h (residual V W A)) = 0 := by
    rw [residual,map_sub,map_smul,map_smul,trL_sub,trL_smul,trL_smul,
      tr_variation hi hb ha,tr_variation le_rfl hb (hi ha),smul_neg,smul_neg,
      smul_comm (H.Cadj:ℂ) b,smul_comm (G.Cadj:ℂ) b,smul_comm (H.Cadj:ℂ) (G.Cadj:ℂ),
      sub_self]
  have hr : trR (adM h (residual V W A)) = 0 := by
    rw [trR_of_flip,flip_ad,hf,show Yangian.flip (residual V W A) = -residual V W A by
      rw [residual,map_sub,map_smul,map_smul,flip_oriented ha,flip_oriented (hi ha),
        smul_neg,smul_neg,neg_sub_neg,neg_sub],map_neg]
    rw [← zero_sub (adM _ _),trL_sub,hl,sub_zero]
    rw [← sub_self (0 : Two d),trL_sub,sub_self]
  have h₁ := place_ptr_left (0:Fin 1) (adM h (residual V W A))
  have h₂ := place_ptr_right (0:Fin 1) (adM h (residual V W A))
  rw [place_apply,padL_apply,Fin.val_zero,Nat.cast_zero,add_zero,toMat_emb,hl,loc_zero] at h₁
  rw [place_apply,padL_apply,Fin.val_zero,Nat.cast_zero,add_zero,toMat_emb,hr,loc_zero] at h₂
  exact ⟨h₁,h₂⟩

end Tensor
end Kpz.Yangian.Range
