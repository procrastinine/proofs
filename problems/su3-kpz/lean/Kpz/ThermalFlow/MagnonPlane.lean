import Kpz.ThermalFlow.MagnonBoost
import Kpz.Fibre.Anchor

/-!
# The energy of a plane wave on a finite ring

The symbol of the real-space hopping kernel is defined for all
real momenta. At every allowed momentum it is exactly the energy
of the single lowering relative to the polarized state.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open scoped Kronecker Fin.CommRing

namespace Kpz.Yangian.Magnon

open Periodic

variable {N d L n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {p F : One d} {κ : ℝ} {h : Two d}


open Kpz.Fibre Kpz.ThermalHierarchy

def plane (p F : One d) (k : ℝ) (L : ℕ) : ChainOp d L :=
  ∑ i : Fin L, ph k (-(i.val:ℤ)) • flipped p F i

/-- Dispersion of the charge obtained after n boost steps. -/
def symbol (κ : ℝ) (n : ℕ) (k : ℝ) := kernel κ n (ph k)

def energy (κ : ℝ) (c : Flows) (k : ℝ) : ℂ :=
  ∑ n ∈ c.support, (c n : ℂ) * symbol κ n k

variable [NeZero L] {k : ℝ} (hk : ph k L = 1)

lemma plane_ne_zero (H : Hopping h p F κ) (k : ℝ) : plane p F k L ≠ 0 := by
  intro hz
  exact ph_ne_zero _ _ (H.independent _ hz 0)

include hk

lemma phase_cast {a b : ℤ} (h : (a:Fin L) = (b:Fin L)) : ph k a = ph k b := by
  have hd : (L:ℤ) ∣ (a-b) :=
    (CharP.intCast_eq_zero_iff (Fin L) L _).mp (by rw [Int.cast_sub,h,sub_self])
  obtain ⟨n,hn⟩ := hd
  have hp : ph k (a-b) = 1 := by
    rw [hn,show ph k ((L:ℤ)*n) = (ph k L)^n from ?_,hk,_root_.one_zpow]
    rw [ph,ph,← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  rw [← sub_add_cancel a b,ph_add,hp,one_mul]

theorem shifted_plane (p F : One d) (s : ℤ) :
    (∑ i : Fin L, ph k (-(i.val:ℤ)) • flipped p F (i+(s:Fin L))) =
      ph k s • plane p F k L := by
  rw [plane,Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.addRight (s:Fin L)) _ _ fun i => ?_
  change _ = ph k s • ph k (-((i+(s:Fin L)).val:ℤ)) • flipped p F (i+(s:Fin L))
  rw [smul_smul,← ph_add]
  congr 1
  apply phase_cast hk
  simp

theorem plane_action {A : ChainOp d L}
    (ha : ∀ j, adM A (flipped p F j) =
      kernel κ n (fun s : ℤ => flipped p F (j+(s:Fin L)))) :
    adM A (plane p F k L) = symbol κ n k • plane p F k L := by
  conv_lhs => rw [plane]
  rw [map_sum]
  simp only [map_smul,ha]
  simp only [← map_smul (kernel κ n)]
  rw [← map_sum (kernel κ n)]
  have e : (∑ i : Fin L, ph k (-(i.val:ℤ)) •
      (fun s : ℤ => flipped p F (i+(s:Fin L)))) =
      (fun s => ph k s • plane p F k L) := by
    ext s : 1
    simp only [Finset.sum_apply,Pi.smul_apply]
    exact shifted_plane hk _ _ _
  rw [e,kernel_scalar,symbol]

variable [NeZero d] (Q : RationalSquare V) (H : Hopping Q.h8 p F κ)
include H

theorem charge_plane (hl : 4*(n+1)+1 < L) :
    adM (Q.chargeAt L n) (plane p F k L) = symbol κ n k • plane p F k L :=
  plane_action hk (H.action Q hl)

theorem flow_plane {c : Flows} (hl : 4 * width c < L) :
    adM (Q.flow L c) (plane p F k L) = energy κ c k • plane p F k L := by
  rw [Q.flow_sum,energy,Finset.sum_smul,ad_skew,map_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hw := width_le.mp (show width c ≤ width c from le_rfl) i hi
  rw [← ad_skew,← Complex.coe_smul,ad_smul_left,charge_plane hk Q H (by omega),smul_smul]

end Kpz.Yangian.Magnon
