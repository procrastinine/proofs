import Kpz.ThermalTransport.PacketShell

/-!
# Passing a bound at one finite length to arbitrarily long waves
-/

noncomputable section

open Filter Kpz.Setting Kpz.Yangian Kpz.ThermalCurrent Kpz.Rows
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.GibbsLimit

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ}
    (G : GibbsLimit η β)

variable {C ρ : ℝ} {W a : ℕ}

def transferCost (a : ℕ) (C ρ : ℝ) :=
  (1+G.packetFactor (a+1)) * G.shellCost a C ρ + 1

theorem transferCost_pos (a : ℕ) (hC : 0 ≤ C) (hρ : 0 ≤ ρ) :
    0 < G.transferCost a C ρ := by
  have := G.shellCost_nonneg a hC hρ
  have := G.packetFactor_nonneg (a+1)
  unfold transferCost
  positivity

variable {G} {x : G.form.H}

private lemma norm_le_norm_add_dist (x y : G.form.H) :
    ‖x‖ ≤ ‖y‖ + dist x y := by
  rw [add_comm,dist_eq_norm]
  exact norm_le_norm_sub_add _ _

/-- Only the tail constant and the support multiplier affect the loss. -/
theorem ApproximableFrom.transfer (h : G.ApproximableFrom W a C ρ x)
    (hW : 1 ≤ W) (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (h₁ : ρ < 1) (k : ℝ) :
    ∀ᶠ L in atTop, ‖G.equilibrium.packet k L x‖ ≤
      G.packetFactor (a+1) * ‖G.equilibrium.packet k W x‖ + G.transferCost a C ρ / W := by
  obtain ⟨v,hv⟩ := h.sequence
  have he := G.packet_diff_limit hC hρ h₁ hW hv k
  filter_upwards [G.packet_local_transfer hW (hv W le_rfl).1 k] with L hL
  have hw := (norm_le_norm_add_dist _ _).trans
    (add_le_add le_rfl (he W))
  refine (norm_le_norm_add_dist _ (G.equilibrium.packet k L (G.form.embed (v W)))).trans ?_
  rw [dist_comm]
  refine (add_le_add (hL.trans (add_le_add
    (mul_le_mul_of_nonneg_left hw (G.packetFactor_nonneg _)) le_rfl)) (he L)).trans_eq ?_
  unfold transferCost
  ring

theorem ApproximableFrom.uniform (h : G.ApproximableFrom W a C ρ x)
    (hW : 1 ≤ W) (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (h₁ : ρ < 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k L, ‖G.equilibrium.packet k L x‖ ≤ D := by
  obtain ⟨v,hv⟩ := h.sequence
  refine ⟨G.packetFactor (a*W) * ‖G.form.embed (v W)‖ + G.shellCost a C ρ / W,
    add_nonneg (mul_nonneg (G.packetFactor_nonneg _) (norm_nonneg _))
      (div_nonneg (G.shellCost_nonneg a hC hρ) (Nat.cast_nonneg _)),fun k L => ?_⟩
  have he := G.packet_diff_limit hC hρ h₁ hW hv k L
  rw [dist_comm] at he
  exact (norm_le_norm_add_dist _ _).trans (add_le_add (G.packet_of_supported
    (hv W le_rfl).1 k L) he)

end Kpz.ThermalTransport.GibbsLimit
