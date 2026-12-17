import Kpz.YangianRange.Compression

/-!
# A unique density modulo differences of translates

Given a traceless density on an interval, take normalized partial traces
from the left. Moving each resulting term one site to the left changes
a sum of translates only at the ends. The resulting density is traceless
on its first site, so distinct translates are orthogonal.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

/-- Append or prepend one spectator spin. -/
abbrev prefixPad (X : Obs d m) : Obs d (m+1) := padL d 0 (m+1) 0 m X
abbrev suffixPad (X : Obs d m) : Obs d (m+1) := padL d 0 (m+1) 1 m X

def coboundary (d m : ℕ) [NeZero d] : Obs d m →ₗ[ℂ] Obs d (m+1) :=
  padL d 0 (m+1) 1 m - padL d 0 (m+1) 0 m

lemma coboundary_apply (X : Obs d m) : coboundary d m X = suffixPad X - prefixPad X := rfl

lemma coboundary_trace (X : Obs d m) : ntr (coboundary d m X) = 0 := by
  rw [coboundary_apply,ntr_sub,ntr_pad (by omega),ntr_pad (by omega),sub_self]

lemma pads_commute (X : Obs d m) :
    prefixPad (suffixPad X) = suffixPad (prefixPad X) := by
  unfold prefixPad suffixPad
  rw [pad_nested (by omega) (by omega),pad_nested (by omega) (by omega),zero_add]

lemma prefix_ptr (X : Obs d (m+1)) :
    (siteMU (0:Fin (m+2))).ptr (prefixPad X) =
      prefixPad ((siteMU (0:Fin (m+1))).ptr X) :=
  ptr_pad (by omega) _ _ rfl _

lemma suffix_ptr (X : Obs d m) :
    (siteMU (0:Fin (m+1))).ptr (suffixPad X) = suffixPad X := by
  apply MU.ptr_of_comm
  exact (pad_after X) _ (by simp)

/-- One-step decomposition of any centered density. -/
theorem normalize (A : Obs d (m+1)) (ha : ntr A = 0) :
    ∃ B : Obs d m, ntr B = 0 ∧
      (siteMU (0:Fin (m+1))).ptr (A - coboundary d m B) = 0 := by
  induction m with
  | zero =>
    refine ⟨0,ntr_zero,?_⟩
    rw [map_zero,sub_zero,ptr_left,empty_eq_zero ((dropLeft_trace A).trans ha),map_zero]
  | succ m ih =>
    let D := dropLeft A
    have hd : ntr D = 0 := (dropLeft_trace A).trans ha
    obtain ⟨B,hb,h⟩ := ih D hd
    let T := D - coboundary d m B
    have ht : ntr T = 0 := by unfold T; rw [ntr_sub,hd,coboundary_trace,sub_zero]
    refine ⟨T + suffixPad B,?_,?_⟩
    · rw [ntr_add,ht,ntr_pad (by omega),hb,zero_add]
    have he : A - coboundary d (m+1) (T + suffixPad B) =
        A - suffixPad D + prefixPad T := by
      simp only [coboundary_apply,show T = D - coboundary d m B from rfl,
        suffixPad,prefixPad,map_add,map_sub]
      rw [show padL d 0 (m+2) 0 (m+1) (padL d 0 (m+1) 1 m B) = _ from pads_commute B]
      abel
    rw [he,MU.ptr_add,MU.ptr_sub,ptr_left,suffix_ptr,sub_self,zero_add,prefix_ptr,
      show (siteMU (0:Fin (m+1))).ptr T = 0 from h,prefixPad,map_zero]

theorem centered_unique {B : Obs d m} (hb : ntr B = 0)
    (he : coboundary d m B = 0) : B = 0 := by
  induction m with
  | zero => exact empty_eq_zero hb
  | succ m ih =>
    have hp := sub_eq_zero.mp (show suffixPad B - prefixPad B = 0 from he)
    have h := congrArg (siteMU (0:Fin (m+2))).ptr hp
    rw [suffix_ptr,prefix_ptr,ptr_left] at h
    have hd : B = prefixPad (dropLeft B) := by
      apply pad_injective (by omega : 1+(m+1) ≤ m+2)
      exact h.trans (pads_commute _)
    have hd' : B = suffixPad (dropLeft B) := by
      apply pad_injective (by omega : 0+(m+1) ≤ m+2)
      exact hp.symm.trans h
    have h₀ := ih ((dropLeft_trace B).trans hb)
      (sub_eq_zero.mpr (hd'.symm.trans hd))
    rw [hd,h₀,prefixPad,map_zero]

end Kpz.Yangian.Range
