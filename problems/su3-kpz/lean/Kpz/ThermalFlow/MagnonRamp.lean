import Kpz.ThermalFlow.MagnonHops

/-!
# A boost based at the flipped site

Put the seam far from the spin flip and measure displacement from
that site. At every point reached by the current hopping kernel,
the periodic weight then agrees exactly with integer displacement.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open scoped Kronecker Fin.CommRing

namespace Kpz.Yangian.Magnon

open Periodic

variable {N d L n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {p F : One d} {κ : ℝ} {h : Two d}


variable [NeZero L]

def seam (r : ℕ) (j : Fin L) := j - ((r+1:ℕ) : Fin L)

def slope (r : ℕ) (j i : Fin L) := ramp ((r+1:ℕ):Fin L) (i - seam r j)

lemma slope_diff (r : ℕ) (j i : Fin L) :
    slope r j i - slope r j (i-1) = 1 - (if i = seam r j then (L:ℂ) else 0) := by
  rw [slope,slope,show i-1-seam r j = i-seam r j-1 by abel,ramp_diff]
  simp only [sub_eq_zero]

lemma seam_far {r : ℕ} (hL : 2*r+1 < L) (j : Fin L) : Apart r j (seam r j) := by
  intro a b ha hb he
  rw [seam,show j-((r+1:ℕ):Fin L)+(b:Fin L) = j + (b:Fin L) - ((r+1:ℕ):Fin L) by abel,
    eq_sub_iff_add_eq,add_assoc,← Nat.cast_add] at he
  have h := congrArg Fin.val (add_left_cancel he)
  rw [Fin.val_natCast,Fin.val_natCast,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at h
  omega

lemma slope_linear {r : ℕ} (hL : 2*r+1 < L) (j : Fin L)
    {s : ℤ} (hs : |s| ≤ (r:ℤ)) : slope r j (j+(s:Fin L)) = (s:ℂ) := by
  rw [abs_le] at hs
  let q := ((r:ℤ)+1+s).toNat
  have hq : (q:ℤ) = (r:ℤ)+1+s := Int.toNat_of_nonneg (by omega)
  have he : j + (s:Fin L) - seam r j = (q:Fin L) := by
    have ht := congrArg (fun z : ℤ => (z:Fin L)) hq
    rw [Int.cast_natCast,Int.cast_add,Int.cast_add,Int.cast_natCast,Int.cast_one] at ht
    rw [ht,seam,Nat.cast_add,Nat.cast_one]
    abel
  rw [slope,ramp,he,Fin.val_natCast,Fin.val_natCast,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  have ht := congrArg (fun z : ℤ => (z:ℂ)) hq
  push_cast at ht ⊢
  rw [ht]
  ring

variable [NeZero d] (Q : RationalSquare V) (hL : 4 ≤ L)

def localBoost (Q : RationalSquare V) (hL : 4 ≤ L) (n : ℕ) (j : Fin L) :=
  ∑ i, slope (2*(n+2)) j i • link hL Q.h8 i

/-- Boost recurrence tested on a single physical site. The seam
drops out before any limit in the ring length is needed. -/
theorem boost_site (hn : 4*(n+2)+1 < L) (j : Fin L) (A : One d) :
    adM (Q.chargeAt L (n+1)) (loc j A) =
      -Complex.I • adM (adM (localBoost Q hL n j) (Q.chargeAt L n)) (loc j A) := by
  have hb := (Q.hierarchy_boost hL (show n+3 ≤ L by omega)).weighted (slope (2*(n+2)) j)
  simp only [slope_diff,sub_smul,one_smul,sum_sub_distrib,ite_smul,zero_smul,
    sum_ite_eq',mem_univ,ite_true] at hb
  have hf := Q.motion_range hL (A ⊗ₖ (1 : One d)) n
    (seam_far (r:=2*(n+2)) (by omega) j)
  rw [link,pair_kron,loc_one,Matrix.mul_one] at hf
  have ha (X Y Z : ChainOp d L) : adM (X-Y) Z = adM X Z - adM Y Z := by
    rw [ad_skew,map_sub,neg_sub,ad_skew X,ad_skew Y]
    abel
  rw [localBoost,hb,ha,ad_smul_left,ad_eq_zero hf.symm.eq,smul_zero,sub_zero,Q.motion_sum,
    ad_smul_left]

end Kpz.Yangian.Magnon
