module

public import Squeezing.GraphEnergyVolumeGeometry
public import Squeezing.GraphEnergyVolumeCount

@[expose] public section

/-!
# Uniform lower pressure including the critical volume correction

Every trial realizes its own grid point with bounded mean-square
error in a single common measurement basis. The sum of the reference
weights is bounded, so some trial gains the logarithm of the number
of grid points over its unmeasured free energy.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Volume
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace
open Finset

open Exchange ThermalQuench GraphDynamics GibbsSymmetry
variable {N : ℕ} {x y p β J Jz : ℝ} {A : Single} {i j : Fin N}
variable {P : Mat N}


variable {c : ℝ}

def lowerCost := 7 + Real.log (4*lineCost^2)

theorem lower (h : Regular P c) (hn : 2 ≤ N) (J Jz β : ℝ) :
    N*Real.log 2 + Real.log (width N (β*J/2)) - lowerCost ≤
      ProductEnergy.logZ (xxz 0 J Jz P) β := by
  let u := β*J/2
  have hN : 0 < N := by omega
  obtain ⟨e,S,hx,hy,hS,hT⟩ := split_basis hn
  let H := xxz 0 J Jz P
  let q := fun z => expval (base H β) (e z)
  let d := ProductEnergy.gibbsFrame (ferro_symm J Jz P) β
  have hq (z) : 0 < q z := DiagonalPressure.pos e z d
  have ht : ∑ z, q z = 1 := d.density.trace_in e
  obtain ⟨i,j,hw⟩ := select hN u hq ht (record S) (record Sᶜ)
  let E := penalty (record S) (record Sᶜ) i.val j.val
  have hl : Real.log (width N u) + Real.log (weight q E) ≤ Real.log (4*lineCost^2) := by
    rw [←Real.log_mul (width_pos hN u).ne' (weight_pos hq E).ne']
    exact Real.log_le_log (mul_pos (width_pos hN u) (weight_pos hq E)) hw
  obtain ⟨p,a,b,hp,hp',hs,hu,hi,hj⟩ := realize hN i j
  obtain ⟨B,hB⟩ := axis_basis N hu
  have hB' : Tilted B a b := hB
  have h₁ := hB'.record_error hp' x_axis (projection_x a b) hx hN hS
  have h₂ := hB'.record_error hp' y_axis (projection_y a b) hy hN hT
  rw [hi] at h₁
  rw [hj] at h₂
  have hE : (∑ z, expval (trial B p) (e z)*E z) ≤ 6 := by
    simp only [E,penalty,mul_add,sum_add_distrib]
    linarith only [h₁,h₂]
  have h₃ := trial_score hN hp hs
  have h₄ := hB'.pressure h hp' hu J Jz β e E
  change N*Real.log 2 + Real.log (width N u) - (7+Real.log (4*lineCost^2)) ≤
    ProductEnergy.logZ H β
  change N*spinEntropy p + N*u*p^2/4 - (∑ z, expval (trial B p) (e z)*E z) -
    Real.log (weight q E) ≤ ProductEnergy.logZ H β at h₄
  linarith only [hl,hE,h₃,h₄]

end Squeezing.GraphEnergy.Volume
