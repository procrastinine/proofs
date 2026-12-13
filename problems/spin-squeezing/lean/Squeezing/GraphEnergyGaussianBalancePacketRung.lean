module

public import Squeezing.GraphEnergyGaussianBalancePacketStep

@[expose] public section

/-!
# Coherent identification along each ladder

Start at the central charge on each length sector. Recursion outward
uses the normalized raising transition above the center and its adjoint
below. Each step fixes the choice of phases for every copy of the spin.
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


variable {U : Op N}

def Spans (N l j : ℕ) (U : Op N) : Prop :=
  U*star U = sector N j l ∧
  (|site N j| ≤ spin N l → star U*U = sector N (N/2) l)

theorem forward (hn : 0 < N) (hj : N/2 ≤ j) (hu : Spans N l j U) :
    let V := advance (edge N j l) (Spin.plane N 1) U
    Spans N l (j+1) V ∧ Spin.plane N 1 * U = (edge N j l:ℂ) • V ∧
      star (Spin.plane N 1) * V = (edge N j l:ℂ) • U := by
  have hz : edge N j l = 0 → sector N (j+1) l = 0 := by
    intro he
    apply sector_zero hn
    by_contra! hh
    exact (edge_pos hn (inside_down hj hh) hh).ne' he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := step_isometry hu.1 (sector_idem _ _ _)
    (sector_lower _ _ _) (edge_left hn _ _) (edge_right hn _ _) hz
  exact ⟨⟨h₁,fun h => (h₂ (edge_pos hn (inside_down hj h) h)).trans
    (hu.2 (inside_down hj h))⟩,h₃,h₄⟩

theorem backward (hn : 0 < N) (hj : j < N/2) (hu : Spans N l (j+1) U) :
    let V := advance (edge N j l) (star (Spin.plane N 1)) U
    Spans N l j V ∧ Spin.plane N 1 * V = (edge N j l:ℂ) • U ∧
      star (Spin.plane N 1) * U = (edge N j l:ℂ) • V := by
  have hz : edge N j l = 0 → sector N j l = 0 := by
    intro he
    apply sector_zero hn
    by_contra! hh
    exact (edge_pos hn hh (inside_up hj hh)).ne' he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := step_isometry (A:=star (Spin.plane N 1)) (R:=sector N j l)
    (d:=edge N j l) hu.1 (sector_idem _ _ _) (by rw [star_star,sector_raise])
    (by rw [star_star,edge_right hn]) (by rw [star_star,edge_left hn]) hz
  rw [star_star] at h₄
  exact ⟨⟨h₁,fun h => (h₂ (edge_pos hn h (inside_up hj h))).trans
    (hu.2 (inside_up hj h))⟩,h₄,h₃⟩

def rung (N l j : ℕ) : Op N :=
  if j < N/2 then advance (edge N j l) (star (Spin.plane N 1)) (rung N l (j+1))
  else if N/2 < j then advance (edge N (j-1) l) (Spin.plane N 1) (rung N l (j-1))
  else sector N (N/2) l
termination_by (N/2-j)+(j-N/2)
decreasing_by all_goals omega

theorem rung_center (N l : ℕ) : rung N l (N/2) = sector N (N/2) l := by
  rw [rung,ite_eq_right (lt_irrefl _),ite_eq_right (lt_irrefl _)]

theorem rung_forward (hj : N/2 ≤ j) (l : ℕ) : rung N l (j+1) =
    advance (edge N j l) (Spin.plane N 1) (rung N l j) := by
  rw [rung,ite_eq_right (by omega : ¬j+1 < N/2),ite_eq_left (by omega : N/2 < j+1)]
  rfl

theorem rung_backward (hj : j < N/2) (l : ℕ) : rung N l j =
    advance (edge N j l) (star (Spin.plane N 1)) (rung N l (j+1)) := by
  rw [rung,ite_eq_left hj]

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
