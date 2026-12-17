import Kpz.YangianEnergy.WardBulk
import Kpz.YangianEnergy.ExchangeCompare
import Kpz.YangianEnergy.ExchangeSpin

/-!
# An exchange derivative on a finite ring

The discrepancy between the centered exchange insertion and twice the
susceptibility divided by the adjoint Casimir is exponentially small
in the distance to the cuts, with a fixed polynomial cost in volume.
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

namespace RationalSquare

variable [NeZero m] (Q : RationalSquare V) (v : Fin N → ℝ) {x : Flows}
    (hx : width x ≤ m) (hL : 4 ≤ L)
    (U : UniformRing (d^m) ‖(Q.localTerm hx).bond‖)

local notation "H" => Q.flow (m*L) x
local notation "E" => centeredExchange (hL.trans (Nat.le_mul_of_pos_left L (NeZero.pos m))) Q.h8 H
local notation "S" => segmentSpin (L := m*L) (V.act v)
local notation "Y" => ordered V (V.act v) (m*L)
local notation "X" => crossing (L := m*L) (V.act v)
local notation "C" => (4*U.C * U.ρ^r)
local notation "B" => (2*‖Q.h8‖ * ((m*L:ℕ):ℝ))
local notation "P" => (‖V.act v‖ * ((m*L:ℕ):ℝ))

local notation "F" => hamiltonian (hL.trans (Nat.le_mul_of_pos_left L (NeZero.pos m))) Q.h8
local notation "p₀" => (loc ((m*(n*8):ℕ):Fin (m*L)) (V.act v))
local notation "p₁" => (loc ((m*(n*24):ℕ):Fin (m*L)) (V.act v))
local notation "W" => (E (m*(n*8)) (m*(n*24)))
local notation "Z" => (S (m*(n*4)) (m*(n*16)))
local notation "T" => (X (m*(n*4)) (m*(n*16)) (m*L) - X 0 (m*(n*4)) (m*(n*16)))
local notation "M" => (X (m*(n*12)) (m*(n*16)) (m*(n*20)))

omit [NeZero d] [NeZero m] [NeZero L] in
private lemma comparison {a b c α δ ε : ℝ} {u w : ℂ} (hc : 0 < c)
    (h₁ : |u.re - a| ≤ α) (h₂ : |w.re - b| ≤ δ)
    (h₃ : ‖(2:ℂ)*u-(c:ℂ)*w‖ ≤ ε) :
    |2*a - c*b| ≤ ε + (2*α + c*δ) := by
  have he := (Complex.abs_re_le_norm _).trans h₃
  rw [Complex.sub_re,Complex.mul_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im] at he
  norm_num at he
  rw [abs_le] at he h₁ h₂ ⊢
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h₂.1 hc.le,
    mul_le_mul_of_nonneg_left h₂.2 hc.le]

theorem exchange_error (hn : L = n*32) (hr : 1 ≤ r) (hr' : 2*r ≤ n) :
    |2 * Q.ringResponse v .spin x (m*L) - G.Cadj * (connected H 1 F M).re| ≤
      ‖gibbs H 1 (spinDeriv (W*Z) Y)‖ +
        (2 * (3 * (C * ‖V.act v‖ * P)) + G.Cadj * (8 * (C * B * P^2))) := by
  have hl := hL.trans (Nat.le_mul_of_pos_left L (NeZero.pos m))
  have he := exchange_cut hl Q.herm Q.invariant (Q.test v) (Q.flow_direction x)
    (Nat.mul_le_mul_left m (by omega : n*8 ≤ n*24)) (Nat.mul_lt_mul_of_pos_left
      (by omega : n*24 < L) (NeZero.pos m))
    (Nat.mul_le_mul_left m (by omega : n*4 ≤ n*16)) (Nat.mul_lt_mul_of_pos_left
      (by omega : n*16 < L) (NeZero.pos m))
  have hz := Q.exchange_compare v hx hL U hn hr hr'
  have hc : |(gibbs H 1 (W*T)).re - (connected H 1 F M).re| ≤ 8 * (C * B * P^2) := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans hz
  refine comparison G.Cadj_pos (Q.spin_compare v hx hL U hn hr hr') hc ?_
  dsimp only at he
  rw [he, Complex.ofReal_ofNat]

set_option maxHeartbeats 600000 in
theorem exchange_rate (hm : 2 * width x < m) :
    ∃ D : BufferRate, ∀ {L n r : ℕ} [NeZero L] (hL : 4 ≤ L),
      L = n*32 → 1 ≤ r → 2*r ≤ n →
      |2 * Q.ringResponse v .spin x (m*L) - G.Cadj *
        (connected (Q.flow (m*L) x) 1
          (hamiltonian (hL.trans (Nat.le_mul_of_pos_left L (NeZero.pos m))) Q.h8)
          (crossing (V.act v) (m*(n*12)) (m*(n*16)) (m*(n*20)))).re| ≤
        D.bound r (m*L) := by
  have hw : width x ≤ m := by omega
  obtain ⟨D,hd⟩ := Q.bulk_ward v hm
  obtain ⟨U⟩ := UniformRing.exists_uniform (d^m) (norm_nonneg (Q.localTerm hw).bond)
  have hp := U.pos
  have ht := G.Cadj_pos
  let D₁ := D.times (2*‖Q.h8‖*‖V.act v‖) 2
  let D₂ : BufferRate := ⟨24*U.C*‖V.act v‖^2,U.ρ,1,by positivity,U.rate,U.decay⟩
  let D₃ : BufferRate := ⟨64*U.C*G.Cadj*‖Q.h8‖*‖V.act v‖^2,U.ρ,3,by positivity,U.rate,U.decay⟩
  refine ⟨D₁.plus (D₂.plus D₃),?_⟩
  intro L n r inst hL hn hr hr'
  have hl := hL.trans (Nat.le_mul_of_pos_left L (NeZero.pos m))
  have hw₁ := centeredExchange_interval hl Q.h8 (Q.flow (m*L) x) (m := m) (n*8) (n*24)
  have hw₂ := OnInterval.spin (L := m*L) (V.act v) m (n*4) (n*16)
  have ha := ((hw₁.enlarge (by omega : n*4 ≤ n*8) le_rfl).mul
    (hw₂.enlarge le_rfl (by omega))).middle hr (by omega) (by omega) (by omega)
  have hc := centeredExchange_norm hl Q.h8 (Q.flow (m*L) x) (a := m*(n*8))
    (Q.flow_herm x) (Nat.mul_le_mul_left m (by omega : n*24 ≤ L))
  have hs := segmentSpin_norm (L := m*L) (V.act v) (m*(n*4)) (m*(n*16))
  have hb := (hd ha).trans (mul_le_mul_of_nonneg_left
    ((norm_mul_le ..).trans (mul_le_mul hc hs (norm_nonneg _) (by positivity))) (D.nonneg ..))
  have he := Q.exchange_error v hw hL U hn hr hr'
  have hu := (add_le_add_right (D₂.plus_le D₃ r (L := m*L)) (D₁.bound r (m*L))).trans
    (D₁.plus_le _ _)
  refine he.trans ((add_le_add_left hb _).trans (le_trans ?_ hu))
  unfold D₁ D₂ D₃
  rw [BufferRate.times_eq _ (by positivity)]
  simp only [BufferRate.bound]
  exact le_of_eq (by ring)

end RationalSquare
end Kpz.Yangian
