import Kpz.YangianEnergy.ExchangeCut

/-!
# Three insertions on two distant arcs

One observable is a centered energy, and the other two are partial
spins. When either arc contains only one of these three insertions,
the product of the means vanishes. We use a common estimate for all
three choices of the isolated factor.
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

variable {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}

theorem exchange_gap (hab : a ≤ b) (hb : b+2*r+1 ≤ u) (hu : u ≤ w) (he : w+2*r ≤ L+a)
    (hw : b₁ ≤ L)
    (hd :
      (a ≤ a₁ ∧ b₁+1 ≤ b ∧ a ≤ a₂ ∧ b₂ ≤ b ∧ u ≤ a₃ ∧ b₃ ≤ w) ∨
      (a ≤ a₂ ∧ b₂ ≤ b ∧ u ≤ a₁ ∧ b₁+1 ≤ w ∧ u ≤ a₃ ∧ b₃ ≤ w ∧ w ≤ L) ∨
      (a ≤ a₂ ∧ b₂ ≤ b ∧ a ≤ a₃ ∧ b₃ ≤ b ∧ u ≤ a₁ ∧ b₁+1 ≤ w) ∨
      (a ≤ a₁ ∧ b₁+1 ≤ b ∧ u ≤ a₂ ∧ b₂ ≤ w ∧ u ≤ a₃ ∧ b₃ ≤ w)) :
    ‖gibbs H 1 (E (m*a₁) (m*b₁) * (S (m*a₂) (m*b₂) * S (m*a₃) (m*b₃)))‖ ≤ C * B * P^2 := by
  have hl := hL.trans (Nat.le_mul_of_pos_left L (NeZero.pos m))
  have hE := centeredExchange_interval hl Q.h8 H (m := m) a₁ b₁
  have h₁ := OnInterval.spin (L := m*L) (V.act v) m a₂ b₂
  have h₂ := OnInterval.spin (L := m*L) (V.act v) m a₃ b₃
  have hz := Q.segment_mean v (hx.trans (Nat.le_mul_of_pos_right m (NeZero.pos L)))
  have hz' := centeredExchange_zero hl Q.h8 H (Q.flow_herm x) (m*a₁) (m*b₁)
  have h₃ : ‖E (m*a₁) (m*b₁)‖ ≤ B :=
    centeredExchange_norm hl Q.h8 H (Q.flow_herm x) (Nat.mul_le_mul_left m hw)
  have h₄ : ‖S (m*a₂) (m*b₂)‖ ≤ P := segmentSpin_norm _ _ _
  have h₅ : ‖S (m*a₃) (m*b₃)‖ ≤ P := segmentSpin_norm _ _ _
  have := U.pos
  have := U.rate
  have h₆ := (norm_mul_le ..).trans (mul_le_mul h₃ h₄ (norm_nonneg _) (by positivity))
  have h₇ := (norm_mul_le ..).trans (mul_le_mul h₃ h₅ (norm_nonneg _) (by positivity))
  have h₈ := (norm_mul_le ..).trans (mul_le_mul h₄ h₅ (norm_nonneg _) (by positivity))
  rcases hd with ⟨he₁,he₂,hp,hq,ht,hv⟩|⟨hp,hq,he₁,he₂,ht,hv,hl'⟩|
      ⟨hp,hq,ht,hv,he₁,he₂⟩|⟨he₁,he₂,hp,hq,ht,hv⟩
  · rw [← mul_assoc]
    have h := Q.arc_pair hx U hL ((hE.enlarge he₁ he₂).mul (h₁.enlarge hp hq))
      (h₂.enlarge ht hv) hab hb hu he (Or.inr (hz _ _))
    exact h.1.trans ((mul_le_mul (mul_le_mul_of_nonneg_left h₆ (by positivity)) h₅
      (norm_nonneg _) (by positivity)).trans_eq (by ring))
  · have hA := h₁.enlarge hp hq
    have hB := hE.enlarge he₁ he₂
    have hcomm : Commute (S (m*a₂) (m*b₂)) (E (m*a₁) (m*b₁)) := by
      apply Commute.of_map (cellMap d m L).injective
      exact commute_separate (hA.cells (by omega)).2 ((hB.cells hl').1.weaken (by omega))
    rw [← mul_assoc,← hcomm.eq,mul_assoc]
    have h := Q.arc_pair hx U hL hA (hB.mul (h₂.enlarge ht hv)) hab hb hu he (Or.inl (hz _ _))
    exact h.1.trans ((mul_le_mul (mul_le_mul_of_nonneg_left h₄ (by positivity)) h₇
      (norm_nonneg _) (by positivity)).trans_eq (by ring))
  · have h := Q.arc_pair hx U hL ((h₁.enlarge hp hq).mul (h₂.enlarge ht hv))
      (hE.enlarge he₁ he₂) hab hb hu he (Or.inr hz')
    exact h.2.trans ((mul_le_mul (mul_le_mul_of_nonneg_left h₈ (by positivity)) h₃
      (norm_nonneg _) (by positivity)).trans_eq (by ring))
  · have h := Q.arc_pair hx U hL (hE.enlarge he₁ he₂)
      ((h₁.enlarge hp hq).mul (h₂.enlarge ht hv)) hab hb hu he (Or.inl hz')
    exact h.1.trans ((mul_le_mul (mul_le_mul_of_nonneg_left h₃ (by positivity)) h₈
      (norm_nonneg _) (by positivity)).trans_eq (by ring))

end RationalSquare
end Kpz.Yangian
