import Kpz.YangianRange.Attachments

/-!
# Projecting the outer sites of a commutator

Projection onto terms using both endpoints commutes with attaching
a bond. This holds for any bond, independent of Lie invariance.
-/

noncomputable section
open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.Setting

namespace Kpz.Yangian.Range

variable {d n : ℕ} [NeZero d]

lemma attach_suffix (h : Obs d 2) (X : Obs d (n+1)) :
    topPart (dRight h (n+1) (suffixPad X)) = 0 := by
  rw [dRight_apply, pads_commute, topPart, map_neg]
  have hl : After 1 (padL d 0 (n+3) (n+1) 2 h) :=
    (pad_after _).weaken (by omega)
  have hr : After 1 (suffixPad (prefixPad X)) := pad_after _
  rw [ad_apply, endsPart_left (((hl.mul hr).sub (hr.mul hl)) 0 (by simp)), neg_zero]

lemma attach_prefix (h : Obs d 2) (X : Obs d (n+1)) :
    dRight h (n+1) (prefixPad X) = 0 := by
  rw [dRight_apply, prefixPad, prefixPad, pad_nested (by omega) (by omega)]
  have hl : Before (n+1) (padL d 0 (n+3) (0+0) (n+1) X) := by
    exact (pad_before _).weaken (by omega)
  rw [ad_eq_zero (commute_separate hl (pad_after h)).symm.eq, neg_zero]

lemma outer_suffix (Z : Obs d 1) (A : Obs d (n+2)) :
    dRight (suffixPad Z) (n+1) A = 0 := by
  rw [dRight_apply, suffixPad, pad_nested (by omega) (by omega)]
  have hl : Before (n+2) (prefixPad A) := (pad_before _).weaken (by omega)
  rw [ad_eq_zero (commute_separate hl (pad_after Z)).symm.eq, neg_zero]

lemma outer_prefix (Z : Obs d 1) (A : Obs d (n+2)) :
    topPart (dRight (prefixPad Z) (n+1) A) = 0 := by
  rw [dRight_apply, prefixPad, pad_nested (by omega) (by omega), topPart, map_neg]
  have hl : Before (n+2) (prefixPad A) := (pad_before _).weaken (by omega)
  have hr : Before (n+2) (padL d 0 (n+3) (n+1+0) 1 Z) := (pad_before _).weaken (by omega)
  rw [ad_apply, endsPart_right (((hr.mul hl).sub (hl.mul hr)) (Fin.last (n+2)) (by simp)),
    neg_zero]

lemma top_attach (h : Obs d 2) (A : Obs d (n+2)) :
    topPart (dRight h (n+1) A) = dRight (topPart h) (n+1) (topPart A) := by
  have he (a b : Obs d 2) (Y : Obs d (n+2)) :
      dRight (a+b) (n+1) Y = dRight a (n+1) Y + dRight b (n+1) Y := by
    simp only [dRight_apply, map_add, ad_apply, add_mul, mul_add]
    abel
  have hs := congrArg (dRight h (n+1)) (topPart_equation A)
  rw [map_add, map_add, attach_prefix, add_zero] at hs
  have ht := congrArg (fun Z => dRight Z (n+1) (topPart A)) (topPart_equation h)
  rw [he, he, outer_suffix, add_zero] at ht
  rw [hs, topPart, map_add, show endsPart _ _ (dRight h _ (suffixPad _)) = _
    from attach_suffix h _, add_zero, ht, map_add,
    show endsPart _ _ (dRight (prefixPad _) _ _) = _ from outer_prefix _ (topPart A),
    add_zero]
  exact (dRight_full (by omega) (topPart_full h) (topPart_full A)).fix

end Kpz.Yangian.Range
