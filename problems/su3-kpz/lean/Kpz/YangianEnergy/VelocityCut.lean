import Kpz.YangianEnergy.HalfRing
import Kpz.YangianEnergy.FlowRing

/-!
# From the continuity equation to a finite-ring speed bound

All coefficients below are measured per physical site. The errors
in the inequality are a covariance of the two halves and the pairing
of one half with a distant current, evaluated at a single time.
-/

noncomputable section
open Fin.NatCast
open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.Singlet Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalHierarchy
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Yangian.Periodic

variable {d L : ℕ} [NeZero L] {H K A B D J Z : ChainOp d L}

variable {q : One d} {n a b : ℕ}

lemma segment_continuity {J : Fin L → ChainOp d L}
    (hd : ∀ i : Fin L, spinDeriv K (loc i q) = J (i-1) - J i) (ha : a ≤ b) (hb : b ≤ L) :
    spinDeriv K (segmentSpin q a b) = J ((a:Fin L)-1) - J ((b:Fin L)-1) := by
  have h := Finset.sum_Ico_sub (fun j : ℕ => J ((j:Fin L)-1)) ha
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, sum_sub_distrib] at h
  change Complex.I • adM K _ = _
  rw [segment_ico q a hb,map_sum,Finset.smul_sum]
  change ∑ i ∈ Ico a b, spinDeriv K (loc (i:Fin L) q) = _
  simp only [hd,sum_sub_distrib]
  exact (neg_sub ..).symm.trans ((congrArg Neg.neg h).trans (neg_sub ..))

lemma packet_continuity {J : Fin L → ChainOp d L}
    (hd : ∀ i : Fin L, spinDeriv K (loc i q) = J (i-1) - J i)
    (hz : Commute K (charge q)) (hr : ∀ i k, rotation d k (J i) = J (i+k))
    (hL : 4*n = L) :
    let j := ((2*n:ℕ):Fin L)
    let W := J (((3*n:ℕ):Fin L)-1)
    spinDeriv K (packet q n n) = (rotation d j W - W) + (rotation d j W - W) := by
  have h₀ : adM K (charge q) = 0 := by rw [ad_apply,hz.eq,sub_self]
  have ht : (((3*n:ℕ):Fin L) - 1) + ((2*n:ℕ):Fin L) = (n:Fin L)-1 := by
    rw [sub_add_eq_add_sub,← Nat.cast_add,show 3*n+2*n = n+L by omega,Nat.cast_add,
      Fin.natCast_self,add_zero]
  dsimp only
  rw [hr,ht,packet,show n+2*n = 3*n by omega]
  have hm := segment_continuity hd (by omega : n ≤ 3*n) (by omega)
  change Complex.I • adM K _ = _
  change Complex.I • adM K _ = _ at hm
  rw [map_sub,map_add,h₀,sub_zero,smul_add,hm]

omit [NeZero L] in
lemma packet_variance (hh : Hᴴ = H) (hq : qᴴ = q) (hL : 4*n = L) :
    (gibbs H 1 (packet q 0 n * packet q 0 n)).re ≤
      (gibbs H 1 (charge q * charge q)).re +
         4 * ‖gibbs H 1 (segmentSpin q 0 (2*n) * segmentSpin q (2*n) L)‖ := by
  let B := segmentSpin (L := L) q 0 (2*n)
  let C := segmentSpin (L := L) q (2*n) L
  have he : charge (L := L) q = B + C := by
    rw [← segment_full_charge,segmentSpin_split q (b:=2*n) (by omega) (by omega)]
  have hb : Bᴴ = B := by simp only [B,segmentSpin,conjTranspose_sum,conjTranspose_loc,hq]
  have hc : Cᴴ = C := by simp only [C,segmentSpin,conjTranspose_sum,conjTranspose_loc,hq]
  have ha : packet (L:=L) q 0 n = B-C := by
    rw [packet,zero_add,he]; unfold B; abel
  rw [ha,he]
  simp only [sub_mul,mul_sub,add_mul,mul_add,gibbs_add,gibbs_sub,Complex.add_re,Complex.sub_re]
  have hh' := (neg_le_abs _).trans (Complex.abs_re_le_norm (gibbs H 1 (B*C)))
  change _ ≤ _ + 4 * ‖gibbs H 1 (B*C)‖
  linarith [Velocity.symmetry hh hb hc]

end Kpz.Yangian.Periodic

namespace Kpz.Yangian.RationalSquare

open Periodic

variable {N d n L : ℕ} [NeZero d] [NeZero L] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c x : Flows} (v : Fin N → ℝ)

theorem velocity_cut (hc : width c + 1 ≤ L) (hx : width x ≤ L)
    (hL : 4*n = L) {T : ℝ} (hT : 0 < T) :
    ∃ t ∈ Set.Ioo 0 T, 4 * |Q.ringResponse v (.current c) x L| ≤
      (L * Q.ringResponse v .spin x L + 4 * ‖gibbs (Q.flow L x) 1
        (segmentSpin (V.act v) 0 (2*n) * segmentSpin (V.act v) (2*n) L)‖) / T +
      8 * |Velocity.test (Q.flow L x) (Q.flow L c) (segmentSpin (V.act v) 0 (2*n))
        (Q.read v (.current c) (((3*n:ℕ):Fin L)-1)) t| := by
  have hw := Nat.le_of_succ_le hc
  have hp : Probe.width (.current c) ≤ L := hc
  have hd := packet_continuity (J := Q.read v (.current c)) (Q.flow_continuity c v)
    (Q.flow_direction c v) (Q.rotate_read v (.current c) hp) hL
  obtain ⟨t,ht,he⟩ := Velocity.estimate (Q.flow_herm x) (Q.flow_herm c)
    (Q.flow_commute hx hw) (Q.translation_flow hx) (Q.translation_flow hw)
    (packet_star (V.act_herm v) 0 n) (packet_star (V.act_herm v) n n)
    (Q.flow_direction c v) (packet_first _ hL) (packet_second _ hL) (packet_twice _ hL)
    (by rw [packet,zero_add]) hd hT
  refine ⟨t,ht,?_⟩
  have hv : (L:ℝ) * Q.ringResponse v .spin x L =
      (gibbs (Q.flow L x) 1 (charge (V.act v) * charge (V.act v))).re := by
    rw [ringResponse_eq,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne L))]
    rfl
  rw [hv,Q.ringResponse_local v (.current c) x hp hx (((3*n:ℕ):Fin L)-1)]
  exact he.trans (add_le_add_left
    (div_le_div_of_nonneg_right (packet_variance (Q.flow_herm x) (V.act_herm v) hL) hT.le) _)

end Kpz.Yangian.RationalSquare
