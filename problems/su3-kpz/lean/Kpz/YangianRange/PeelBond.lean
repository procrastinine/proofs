import Kpz.YangianRange.RankOne

/-!
# Testing a two-site density against the longest part of a charge

The left and right attachments commute at opposite ends. Probing the
rightmost spin therefore removes the last attachment while retaining
divisibility by the bond at the left. Iteration gives a three-site
equation, independently of the range of the charge.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

variable {h X : Obs d 2}

lemma attachment_exchange (A B : Obs d 2) :
    dRight A 1 B = dLeft B 1 A := by
  rw [dRight_apply,dLeft_apply,prefixPad,suffixPad,ad_skew,neg_neg]

lemma Rigid.peel (r : Rigid V h) (hf : Full X)
    (he : dLeft X (m+1) (highest h m) ∈ LinearMap.range (dLeft h (m+1))) :
    dLeft X 1 h ∈ LinearMap.range (dLeft h 1) := by
  induction m with
  | zero => exact he
  | succ m ih =>
    obtain ⟨b,hb⟩ := r.detects
    obtain ⟨hf',_,hz,_⟩ := r.generates m
    apply ih
    apply hb.peel_right (dLeft_full (by omega) hf hf')
    rw [← dLeft_right_mixed (by omega),← show dLeft h (m+1) (highest h m) =
      dRight h (m+1) (highest h m) from hz]
    exact he

theorem Rigid.three_sites (r : Rigid V h) (hf : Full X)
    (hz : Balanced X (highest h m)) :
    ∃ Y : Obs d 2, dLeft X 1 h = dLeft h 1 Y := by
  suffices dLeft X (m+1) (highest h m) ∈ LinearMap.range (dLeft h (m+1)) by
    obtain ⟨Y,hY⟩ := r.peel hf this
    exact ⟨Y,hY.symm⟩
  rw [show dLeft X (m+1) (highest h m) = dRight X (m+1) (highest h m) from hz]
  cases m with
  | zero => exact ⟨X,(attachment_exchange X h).symm⟩
  | succ m =>
    rw [highest,← dLeft_right_mixed (by omega)]
    exact ⟨_,rfl⟩

end Kpz.Yangian.Range
