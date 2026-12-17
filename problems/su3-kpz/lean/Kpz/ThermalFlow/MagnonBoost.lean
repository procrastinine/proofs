import Kpz.ThermalFlow.MagnonRamp
import Kpz.ThermalFlow.MagnonKernel

/-!
# The physical hopping kernel of every local flow

The boost of the preceding charge is tested at the flipped site.
The distant seam term commutes with all operators there. First use
this fact for the site projection to prove stability of the product
state, then use it for the lowering to compute the full matrix of
the next charge on the one-flip space.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open scoped Kronecker Fin.CommRing

namespace Kpz.Yangian.Magnon

open Periodic

variable {N d L n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {p F : One d} {κ : ℝ} {h : Two d}


variable [NeZero L] [NeZero d] (Q : RationalSquare V)
    (H : Hopping Q.h8 p F κ)
include H

omit [NeZero d] in
lemma Hopping.commute_boost {n : ℕ} (hL : 4 ≤ L) (j : Fin L)
    (hc : Commute (Q.chargeAt L n) (polarized p L)) :
    Commute (adM (localBoost Q hL n j) (Q.chargeAt L n)) (polarized p L) :=
  (show Commute (polarized p L) (adM (localBoost Q hL n j) (Q.chargeAt L n)) from
    commute_ad (H.weighted_stable hL Q.herm _).symm.eq hc.symm.eq).symm

theorem Hopping.commute_charge (hn : 4*(n+1)+1 < L) :
    Commute (Q.chargeAt L n) (polarized p L) := by
  have hL : 4 ≤ L := by omega
  induction n with
  | zero =>
    rw [Q.chargeAt_zero hL]
    exact Commute.sum_left _ _ _ (fun i _ => H.link_stable hL Q.herm i)
  | succ n ih =>
    apply stable_of_local H.herm H.idem (Q.chargeAt_herm _)
    intro j
    have hc := H.commute_boost Q hL j (ih (by omega))
    rw [boost_site Q hL hn,Matrix.smul_mul,← add_zero
      (adM _ (loc j p) * polarized p L)]
    have hz := ad_eq_zero hc.eq
    rw [← Matrix.mul_zero (loc j p),← hz,← ad_mul,holds H.idem,hz,smul_zero,Matrix.mul_zero]

lemma Hopping.boost_flip (hL : 4 ≤ L) (hn : 4*(n+2)+1 < L) (j : Fin L) :
    adM (Q.chargeAt L (n+1)) (flipped p F j) =
      -Complex.I • adM (adM (localBoost Q hL n j) (Q.chargeAt L n)) (flipped p F j) := by
  have he := H.commute_charge Q (n:=n+1) hn
  have hc := H.commute_boost Q hL j (H.commute_charge Q (n:=n) (by omega))
  rw [flipped,ad_mul,ad_mul,ad_eq_zero he.eq,ad_eq_zero hc.eq,Matrix.mul_zero,
    add_zero,add_zero,boost_site Q hL hn,Matrix.smul_mul]

omit [NeZero d] in
lemma Hopping.boost_displace (hL : 4 ≤ L) (hn : 4*(n+2)+1 < L) (j : Fin L)
    (s : ℤ) (hs : |s| ≤ (n:ℤ)+1) :
    adM (localBoost Q hL n j) (flipped p F (j+(s:Fin L))) =
       (κ:ℂ) • ((s:ℂ) • (flipped p F (j+((s+1:ℤ):Fin L)) - flipped p F (j+(s:Fin L))) +
        ((s:ℂ) - 1) • (flipped p F (j+((s-1:ℤ):Fin L)) - flipped p F (j+(s:Fin L)))) := by
  have he (b : ℤ) (hb : |b| ≤ (n:ℤ)+2) :
      slope (2*(n+2)) j (j+(b:Fin L)) = (b:ℂ) :=
    slope_linear (by omega) j (by omega)
  rw [localBoost,H.weighted hL Q.herm,he s (by omega),Int.cast_add,Int.cast_one,
    ← add_assoc,Int.cast_sub,Int.cast_one,← add_sub_assoc,
    show slope (2*(n+2)) j (j+(s:Fin L)-1) = (s:ℂ)-1 by
      simpa only [Int.cast_sub,Int.cast_one,add_sub_assoc] using
        he (s-1) (by rw [abs_le] at hs ⊢; omega)]

omit [NeZero d] in
lemma Hopping.boost_center (hL : 4 ≤ L) (hn : 4*(n+2)+1 < L) (j : Fin L) :
    adM (localBoost Q hL n j) (flipped p F j) =
       (κ:ℂ) • (flipped p F j - flipped p F (j-1)) := by
  have he := H.boost_displace Q hL hn j 0 (by rw [abs_zero]; omega)
  simpa only [Int.cast_zero,add_zero,zero_smul,zero_add,zero_sub,Int.cast_neg,
    Int.cast_one,neg_one_smul,neg_sub,sub_eq_add_neg,neg_add_rev,neg_neg] using he

theorem Hopping.action (hn : 4*(n+1)+1 < L) (j : Fin L) :
    adM (Q.chargeAt L n) (flipped p F j) =
      kernel κ n (fun s : ℤ => flipped p F (j+(s:Fin L))) := by
  have hL : 4 ≤ L := by omega
  induction n generalizing j with
  | zero =>
    rw [Q.chargeAt_zero hL,H.hamiltonian hL Q.herm,kernel_zero,laplace_apply]
    simp only [Int.cast_one,Int.cast_zero,add_zero,zero_add,
      Int.cast_neg,sub_eq_add_neg]
  | succ n ih =>
    rw [H.boost_flip Q hL hn,ad_bracket,H.boost_center Q hL hn,
      map_smul,map_sub,ih (by omega),ih (by omega),kernel_map]
    have e (s : ℤ) : j-1+(s:Fin L) = j+((s-1:ℤ):Fin L) := by
      rw [Int.cast_sub,Int.cast_one]
      abel
    simp only [e]
    exact kernel_displace _ _ (H.boost_displace Q hL hn j)

end Kpz.Yangian.Magnon
