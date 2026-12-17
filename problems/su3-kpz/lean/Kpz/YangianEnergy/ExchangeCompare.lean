import Kpz.YangianEnergy.ExchangeGap

/-!
# Replacing a partial exchange by the periodic charge

The ordered-spin difference has two cuts. The nearer one is the
observable used for the first moment. Splitting the exchange into
intervals puts one of the three centered insertions on a separate
arc in each discarded term.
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

omit [NeZero d] in
lemma exchange_expansion (hn : L = n*32) :
    let T := fun i j k l p q =>
      gibbs H 1 (E (m*i) (m*j) * (S (m*k) (m*l) * S (m*p) (m*q)))
    gibbs H 1 (E (m*(n*8)) (m*(n*24)) *
      (X (m*(n*4)) (m*(n*16)) (m*L) - X 0 (m*(n*4)) (m*(n*16)))) -
      connected H 1 F (X (m*(n*12)) (m*(n*16)) (m*(n*20))) =
      ((T (n*8) (n*14) (n*4) (n*12) (n*16) L +
        T (n*14) (n*24) (n*4) (n*12) (n*16) L) +
       (T (n*8) (n*18) (n*12) (n*16) (n*20) L +
        T (n*18) (n*24) (n*12) (n*16) (n*20) L) -
       (T (n*8) (n*24) 0 (n*4) (n*4) (n*6) +
        T (n*8) (n*24) 0 (n*4) (n*6) (n*16))) -
       (T 0 (n*8) (n*12) (n*16) (n*16) (n*20) +
        T (n*24) L (n*12) (n*16) (n*16) (n*20)) := by
  intro T
  have hh : m*L = m*n*32 := by rw [hn,← Nat.mul_assoc]
  have h4 : m*(n*4) = m*n*4 := (Nat.mul_assoc m n 4).symm
  have h6 : m*(n*6) = m*n*6 := (Nat.mul_assoc m n 6).symm
  have h8 : m*(n*8) = m*n*8 := (Nat.mul_assoc m n 8).symm
  have h12 : m*(n*12) = m*n*12 := (Nat.mul_assoc m n 12).symm
  have h14 : m*(n*14) = m*n*14 := (Nat.mul_assoc m n 14).symm
  have h16 : m*(n*16) = m*n*16 := (Nat.mul_assoc m n 16).symm
  have h18 : m*(n*18) = m*n*18 := (Nat.mul_assoc m n 18).symm
  have h20 : m*(n*20) = m*n*20 := (Nat.mul_assoc m n 20).symm
  have h24 : m*(n*24) = m*n*24 := (Nat.mul_assoc m n 24).symm
  unfold T
  rw [← gibbs_centered_mul,← centeredExchange_full,
    centeredExchange_split _ _ _ (Nat.zero_le (m*(n*8))) (by omega : m*(n*8) ≤ m*L),
    centeredExchange_split _ _ _ (by omega : m*(n*8) ≤ m*(n*24)) (by omega : m*(n*24) ≤ m*L),
    crossing_split _ (by omega : m*(n*4) ≤ m*(n*12)) (by omega : m*(n*12) ≤ m*(n*16))
      (by omega : m*(n*16) ≤ m*(n*20)) (by omega : m*(n*20) ≤ m*L)]
  simp only [crossing,Matrix.mul_sub,Matrix.mul_add,Matrix.add_mul]
  rw [segmentSpin_split _ (by omega : m*(n*4) ≤ m*(n*6)) (by omega : m*(n*6) ≤ m*(n*16))]
  have h₁ : E (m*(n*8)) (m*(n*24)) * (S (m*(n*4)) (m*(n*12)) * S (m*(n*16)) (m*L)) =
      E (m*(n*8)) (m*(n*14)) * (S (m*(n*4)) (m*(n*12)) * S (m*(n*16)) (m*L)) +
      E (m*(n*14)) (m*(n*24)) * (S (m*(n*4)) (m*(n*12)) * S (m*(n*16)) (m*L)) := by
    rw [centeredExchange_split _ _ _ (by omega : m*(n*8) ≤ m*(n*14))
      (by omega : m*(n*14) ≤ m*(n*24)),add_mul]
  have h₂ : E (m*(n*8)) (m*(n*24)) * (S (m*(n*12)) (m*(n*16)) * S (m*(n*20)) (m*L)) =
      E (m*(n*8)) (m*(n*18)) * (S (m*(n*12)) (m*(n*16)) * S (m*(n*20)) (m*L)) +
      E (m*(n*18)) (m*(n*24)) * (S (m*(n*12)) (m*(n*16)) * S (m*(n*20)) (m*L)) := by
    rw [centeredExchange_split _ _ _ (by omega : m*(n*8) ≤ m*(n*18))
      (by omega : m*(n*18) ≤ m*(n*24)),add_mul]
  rw [h₁,h₂]
  simp only [Nat.mul_zero,Matrix.mul_add,gibbs_add,gibbs_sub]
  abel

theorem exchange_compare (hn : L = n*32) (hr : 1 ≤ r) (hr' : 2*r ≤ n) :
    ‖gibbs H 1 (E (m*(n*8)) (m*(n*24)) *
      (X (m*(n*4)) (m*(n*16)) (m*L) - X 0 (m*(n*4)) (m*(n*16)))) -
      connected H 1 F (X (m*(n*12)) (m*(n*16)) (m*(n*20)))‖ ≤
      8 * (C * B * P^2) := by
  have h0 := Q.exchange_gap v hx hL U (r := r)
    (a := 0) (b := n*8+1) (u := (n*12)) (w := (n*20))
    (a₁ := 0) (b₁ := (n*8)) (a₂ := (n*12)) (b₂ := (n*16)) (a₃ := (n*16)) (b₃ := (n*20))
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by right; right; right; omega)
  have h1 := Q.exchange_gap v hx hL U (r := r)
    (a := (n*12)) (b := (n*20)) (u := (n*24)) (w := L+1)
    (a₁ := (n*24)) (b₁ := L) (a₂ := (n*12)) (b₂ := (n*16)) (a₃ := (n*16)) (b₃ := (n*20))
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by right; right; left; omega)
  have h2 := Q.exchange_gap v hx hL U (r := r)
    (a := (n*4)) (b := n*14+1) (u := (n*16)) (w := L)
    (a₁ := (n*8)) (b₁ := (n*14)) (a₂ := (n*4)) (b₂ := (n*12)) (a₃ := (n*16)) (b₃ := L)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by left; omega)
  have h3 := Q.exchange_gap v hx hL U (r := r)
    (a := (n*4)) (b := (n*12)) (u := (n*14)) (w := L)
    (a₁ := (n*14)) (b₁ := (n*24)) (a₂ := (n*4)) (b₂ := (n*12)) (a₃ := (n*16)) (b₃ := L)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by right; left; omega)
  have h4 := Q.exchange_gap v hx hL U (r := r)
    (a := (n*8)) (b := n*18+1) (u := (n*20)) (w := L)
    (a₁ := (n*8)) (b₁ := (n*18)) (a₂ := (n*12)) (b₂ := (n*16)) (a₃ := (n*20)) (b₃ := L)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by left; omega)
  have h5 := Q.exchange_gap v hx hL U (r := r)
    (a := (n*12)) (b := (n*16)) (u := (n*18)) (w := L)
    (a₁ := (n*18)) (b₁ := (n*24)) (a₂ := (n*12)) (b₂ := (n*16)) (a₃ := (n*20)) (b₃ := L)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by right; left; omega)
  have h6 := Q.exchange_gap v hx hL U (r := r)
    (a := 0) (b := (n*6)) (u := (n*8)) (w := n*24+1)
    (a₁ := (n*8)) (b₁ := (n*24)) (a₂ := 0) (b₂ := (n*4)) (a₃ := (n*4)) (b₃ := (n*6))
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by right; right; left; omega)
  have h7 := Q.exchange_gap v hx hL U (r := r)
    (a := 0) (b := (n*4)) (u := (n*6)) (w := n*24+1)
    (a₁ := (n*8)) (b₁ := (n*24)) (a₂ := 0) (b₂ := (n*4)) (a₃ := (n*6)) (b₃ := (n*16))
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by right; left; omega)
  rw [Q.exchange_expansion v hL hn]
  have hadd (a b : ℂ) (z : ℝ) (ha : ‖a‖ ≤ z) (hb : ‖b‖ ≤ z) : ‖a+b‖ ≤ z+z :=
    (norm_add_le ..).trans (add_le_add ha hb)
  have t₁ := hadd _ _ _ h2 h3
  have t₂ := hadd _ _ _ h4 h5
  have t₃ := hadd _ _ _ h6 h7
  have t₄ := hadd _ _ _ h0 h1
  refine (norm_sub_le ..).trans ((add_le_add ((norm_sub_le ..).trans
    (add_le_add (hadd _ _ _ t₁ t₂) t₃)) t₄).trans_eq ?_)
  ring

end RationalSquare
end Kpz.Yangian
