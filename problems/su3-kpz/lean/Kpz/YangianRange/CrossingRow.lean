import Kpz.YangianRange.CrossingProduct

/-!
# Intertwining and one-site shifts of an insertion

The intertwining defect vanishes on a product of gates. On the
difference of two adjacent insertions, it is the difference of the
two corresponding defects. The two statements use the same product
rule, applied at opposite ends of the row.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalTransport.Auxiliary Kpz.Setting
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Range.Crossing

open Periodic Block Row

variable {N d m n L o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

variable {z : ℂ} {R : Two d} {X : register d m}

lemma variation_parts (h : L = n+m) {X : register d n} {Y : register d m}
    (hx : Symmetric V X) (hy : Symmetric V Y) (z : ℂ) (a : Fin N) :
    variation V z a (pad L n Y * pad L 0 X) =
      pad L n (variation V z a Y) * pad L 0 X +
        pad L n Y * pad L 0 (variation V z a X) := by
  subst L
  exact variation_join hx hy _ _

omit [NeZero d] in
lemma singleton_sym (hr : Conserves V R) :
    Symmetric V (thA (0:Fin 1) R) := fun a => joint_commutes (hr a).symm _

lemma var_first (hz : z ≠ 0) (hr : Conserves V R) (he : relation V V.T z⁻¹ R)
    (hx : Symmetric V X) (a : Fin N) :
    variation V z a (pad (m+1) 1 X * thA 0 R) =
      pad (m+1) 1 (variation V z a X) * thA 0 R := by
  have h := variation_parts (by omega : m+1 = 1+m) (singleton_sym hr) hx z a
  rw [singleton_equation hz he,map_zero,Matrix.mul_zero,add_zero,
    pad_step R (by omega) (by simp : (0:Fin (m+1)).val=0+(0:Fin 1).val)] at h
  exact h

lemma var_last (hz : z ≠ 0) (hr : Conserves V R) (he : relation V V.T z⁻¹ R)
    (hx : Symmetric V X) (a : Fin N) :
    variation V z a (thA (Fin.last m) R * pad (m+1) 0 X) =
      thA (Fin.last m) R * pad (m+1) 0 (variation V z a X) := by
  have h := variation_join hx (singleton_sym hr) z a
  rw [singleton_equation hz he,map_zero,Matrix.zero_mul,zero_add,
    pad_step R (by omega) (by simp : (Fin.last m).val=m+(0:Fin 1).val)] at h
  exact h

lemma variation_run (hz : z ≠ 0) (hr : Conserves V R) (he : relation V V.T z⁻¹ R)
    (m : ℕ) (a : Fin N) : variation V z a (run R m) = 0 := by
  induction m with
  | zero =>
    have h (b : Fin N) : target V 0 b = 0 := by simp [target,sumSpin,phys]
    have ht : edge V 0 a = 0 := by simp [edge,twist,h]
    rw [run_zero,variation,defect,ht,ad_eq_zero (Commute.one_right _).eq,
      ad_eq_zero (Commute.one_right _).eq,Matrix.zero_mul,Matrix.mul_zero,add_zero,
      sub_zero,smul_zero,add_zero]
  | succ m ih =>
    rw [run_last,var_last hz hr he (run_sym hr m),ih,map_zero,Matrix.mul_zero]

lemma variation_cut (hz : z ≠ 0) (hr : Conserves V R) (he : relation V V.T z⁻¹ R)
    (hx : Symmetric V X) (a : Fin N) :
    variation V z a (cut R X) = cut R (variation V z a X) := by
  rw [cut_apply,variation_sub,var_first hz hr he hx,var_last hz hr he hx,cut_apply]

lemma shift_commutator (R : Two d) (B : Obs d m) :
    adM (phys (coboundary d m B)) (run R (m+1)) =
      cut R (adM (phys B) (run R m)) := by
  have hl : Commute (phys (prefixPad B)) (thA (Fin.last m) R) :=
    commute_siteHom_thA ((pad_before B) _ (by simp)) _
  have hr : Commute (phys (suffixPad B)) (thA (0:Fin (m+1)) R) :=
    commute_siteHom_thA ((pad_after B) _ (by simp)) _
  have hs {o : ℕ} (h : o+m ≤ m+1) :
      adM (phys (padL d 0 (m+1) o m B)) (pad (m+1) o (run R m)) =
      pad (m+1) o (adM (phys B) (run R m)) := by
    rw [ad_apply,ad_apply,map_sub,pad_mul _ _ h,pad_mul _ _ h,phys,pad_site]
  have h₁ : adM (phys (suffixPad B)) (run R (m+1)) =
      pad (m+1) 1 (adM (phys B) (run R m)) * thA 0 R := by
    rw [run_first,ad_mul,ad_eq_zero hr.eq,Matrix.mul_zero,add_zero,suffixPad,hs (by omega)]
  have h₂ : adM (phys (prefixPad B)) (run R (m+1)) =
      thA (Fin.last m) R * pad (m+1) 0 (adM (phys B) (run R m)) := by
    rw [run_last,ad_mul,ad_eq_zero hl.eq,Matrix.zero_mul,zero_add,prefixPad,hs (by omega)]
  rw [coboundary_apply,phys,map_sub,ad_skew _ (run _ _),map_sub,ad_skew (run _ _),
    ad_skew (run _ _),neg_sub,neg_sub_neg,cut_apply]
  exact congrArg₂ (· - ·) h₁ h₂

end Kpz.Yangian.Range.Crossing
