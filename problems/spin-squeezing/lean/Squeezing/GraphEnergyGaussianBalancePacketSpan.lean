module

public import Squeezing.GraphEnergyGaussianBalancePacketRung

@[expose] public section

/-!
# Initial and final spaces of the ladder maps

On a given spin sector, the map from the central charge to a chosen
charge is a coisometry onto that charge. When the ladder reaches the
chosen charge its initial space is the entire central sector.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

open GibbsSymmetry RotationSpectrum.Radius
open Finset
open GraphSpin (P P_commute P_idem P_hermitian P_mul casimir_P spin)
namespace Packet

variable {N j k l : ℕ}


theorem rung_span (hn : 0 < N) (l j : ℕ) : Spans N l j (rung N l j) := by
  rcases lt_trichotomy j (N/2) with hj|hj|hj
  · rw [rung_backward hj]
    exact (backward hn hj (rung_span hn l (j+1))).1
  · rw [hj,rung_center,Spans,sector_star,sector_idem]
    exact ⟨rfl,fun _ => rfl⟩
  have h : N/2 ≤ j-1 := by omega
  have ht := (forward hn h (rung_span hn l (j-1))).1
  rw [←rung_forward h,Nat.sub_add_cancel (by omega : 1 ≤ j)] at ht
  exact ht
termination_by (N/2-j)+(j-N/2)
decreasing_by all_goals omega

theorem rung_edge (hn : 0 < N) (l j : ℕ) :
    Spin.plane N 1 * rung N l j = (edge N j l:ℂ) • rung N l (j+1) ∧
      star (Spin.plane N 1) * rung N l (j+1) = (edge N j l:ℂ) • rung N l j := by
  rcases lt_or_ge j (N/2) with h|h
  · rw [rung_backward h]
    exact (backward hn h (rung_span hn l (j+1))).2
  rw [rung_forward h]
  exact (forward hn h (rung_span hn l j)).2

theorem rung_zero (hn : 0 < N) (h : spin N l < |site N j|) :
    rung N l j = 0 :=
  mul_star_self_eq_zero.mp ((rung_span hn l j).1.trans (sector_zero hn h))

theorem left_rung (hn : 0 < N) (l j : ℕ) : P N l * rung N l j = rung N l j := by
  apply fixed_left (rung_span hn l j).1
  rw [sector,←mul_assoc,(P_C N l j).eq,mul_assoc,P_idem]

theorem right_rung (hn : 0 < N) (l j : ℕ) : rung N l j * P N l = rung N l j := by
  rcases le_or_gt |site N j| (spin N l) with h|h
  · apply fixed_right ((rung_span hn l j).2 h) (P_star N l)
    rw [sector,←mul_assoc,(P_C N l _).eq,mul_assoc,P_idem]
  rw [rung_zero hn h,zero_mul]

theorem left_rung_zero (hn : 0 < N) (h : k ≠ l) (j : ℕ) : P N k * rung N l j = 0 := by
  rw [←left_rung hn l j,←mul_assoc,P_mul h,zero_mul]

theorem right_rung_zero (hn : 0 < N) (h : k ≠ l) (j : ℕ) : rung N l j * P N k = 0 := by
  rw [←right_rung hn l j,mul_assoc,P_mul h.symm,mul_zero]

theorem rung_large (hn : 0 < N) (h : N < l) (j : ℕ) : rung N l j = 0 := by
  rw [←left_rung hn l j,GraphSpin.P_zero (by omega : N < 2*l),zero_mul]

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
