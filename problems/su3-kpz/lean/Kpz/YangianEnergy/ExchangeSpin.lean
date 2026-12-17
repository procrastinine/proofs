import Kpz.YangianEnergy.CellInterval
import Kpz.YangianEnergy.ResponseLinear

/-!
# The spin surviving the exchange variation

Translation invariance evaluates the susceptibility per site by one
spin times the total spin. An interior spin paired with the partial
spin has the same limit, whereas an exterior spin gives zero.
-/

noncomputable section

open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.ThermalHierarchy
open scoped Topology Matrix.Norms.L2Operator

namespace Kpz.Yangian

open Periodic Cells Kpz.ThermalState Fin.NatCast

variable {N d m n L : ℕ} [NeZero d] [NeZero L] {G : LieAlg N} {V : Rep G (Fin d)}
    {h : Two d} {q : One d} {σ : ℝ} {v : Fin N → ℝ}

variable {a b e f u w r s : ℕ}

namespace Cells.OnInterval

omit [NeZero d] in
lemma first [NeZero m] (q : One d) (a : ℕ) :
    OnInterval m a (a+1) (L := L) (loc (↑(m*a:ℕ):Fin L) q) := by
  have hm := NeZero.pos m
  exact OnInterval.iff.mpr fun X hx => hx _ le_rfl (by rw [Nat.mul_succ]; omega) q

end Cells.OnInterval

namespace Periodic

omit [NeZero d] [NeZero L] in
lemma segment_full_charge (q : One d) : segmentSpin q 0 L = charge (L := L) q := by
  simp [segmentSpin,charge]

end Periodic
namespace RationalSquare

variable [NeZero m] (Q : RationalSquare V) (v : Fin N → ℝ) {x : Flows}
    (hx : width x ≤ m) (hL : 4 ≤ L)
    (U : UniformRing (d^m) ‖(Q.localTerm hx).bond‖)

local notation "H" => Q.flow (m*L) x
local notation "S" => segmentSpin (L := m*L) (V.act v)
local notation "C" => (4*U.C * U.ρ^r)
local notation "P" => (‖V.act v‖ * ((m*L:ℕ):ℝ))

lemma ringResponse_loc (hx : width x ≤ L) (i : Fin L) :
    Q.ringResponse v .spin x L =
      (gibbs (Q.flow L x) 1 (loc i (V.act v) * charge (V.act v))).re := by
  have hp : Probe.width .spin ≤ L := show 1 ≤ L from NeZero.pos L
  rw [Q.ringResponse_local v .spin x hp hx i, gibbs_cycle _ _ _ _ (Q.flow_direction x v)]
  rfl

local notation "p₀" => (loc ((m*(n*8):ℕ):Fin (m*L)) (V.act v))
local notation "p₁" => (loc ((m*(n*24):ℕ):Fin (m*L)) (V.act v))

include hL in
theorem spin_compare (hn : L = n*32) (hr : 1 ≤ r) (hr' : 2*r ≤ n) :
    |(gibbs H 1 (p₀ * S (m*(n*4)) (m*(n*16))) -
      gibbs H 1 (p₁ * S (m*(n*4)) (m*(n*16)))).re -
      Q.ringResponse v .spin x (m*L)| ≤ 3 * (C * ‖V.act v‖ * P) := by
  have hf := hx.trans (Nat.le_mul_of_pos_right m (NeZero.pos L))
  have hz := Q.segment_mean v hf
  have h8 := OnInterval.first (m := m) (L := m*L) (V.act v) (n*8)
  have h24 := OnInterval.first (m := m) (L := m*L) (V.act v) (n*24)
  have h₁ := Q.arc_pair hx U hL (OnInterval.spin _ m 0 (n*4)) h8
    (r := r) (by omega) (by omega) (by omega) (by omega) (Or.inl (hz _ _))
  have h₂ := Q.arc_pair hx U hL h8 (OnInterval.spin _ m (n*16) L)
    (r := r) (by omega) (by omega) (by omega) (by omega) (Or.inr (hz _ _))
  have h₃ := Q.arc_pair hx U hL (OnInterval.spin _ m (n*4) (n*16)) h24
    (r := r) (by omega) (by omega) (by omega) (by omega) (Or.inl (hz _ _))
  have := U.pos
  have := U.rate
  have hs : ‖S 0 (m*(n*4))‖ ≤ P := segmentSpin_norm _ _ _
  have ht : ‖S (m*(n*16)) (m*L)‖ ≤ P := segmentSpin_norm _ _ _
  have hu : ‖S (m*(n*4)) (m*(n*16))‖ ≤ P := segmentSpin_norm _ _ _
  have hp : ‖p₀‖ ≤ ‖V.act v‖ := Kpz.Experiment.norm_loc_op_le _ _
  have hq : ‖p₁‖ ≤ ‖V.act v‖ := Kpz.Experiment.norm_loc_op_le _ _
  have ha := h₁.2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity)) hp
    (norm_nonneg _) (by positivity))
  have hb := h₂.1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) ht
    (norm_nonneg _) (by positivity))
  have hc := h₃.2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity)) hq
    (norm_nonneg _) (by positivity))
  have hcut : charge (L := m*L) (V.act v) =
      S 0 (m*(n*4)) + (S (m*(n*4)) (m*(n*16)) + S (m*(n*16)) (m*L)) := by
    rw [← segment_full_charge,← segmentSpin_split _ (Nat.mul_le_mul_left m (by omega : n*4 ≤ n*16))
      (Nat.mul_le_mul_left m (by omega)),← segmentSpin_split _ (Nat.zero_le _)
      (Nat.mul_le_mul_left m (by omega))]
  rw [Q.ringResponse_loc v hf ((m*(n*8):ℕ)),hcut,mul_add,mul_add,gibbs_add,gibbs_add,
    ← Complex.sub_re]
  have hid (a b c d : ℂ) : a-b-(c+(a+d)) = -(c+d+b) := by ring
  rw [hid,Complex.neg_re,abs_neg]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le ..).trans ((add_le_add
    ((norm_add_le ..).trans (add_le_add ha hb)) hc).trans_eq ?_))
  ring

end RationalSquare
end Kpz.Yangian
