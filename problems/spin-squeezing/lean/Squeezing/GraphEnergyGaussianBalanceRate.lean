module

public import Squeezing.GraphEnergyGaussianBalanceMass

@[expose] public section

/-!
# A rate in squared Hellinger distance

The cost of transporting the Gibbs root enters quadratically. The
remaining terms involve the squared radial fluctuation and a spin
commutator of order one over the volume.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

open GibbsSymmetry RotationSpectrum.Radius

variable {N : ℕ} {w : Magnet N} {β a D : ℝ}
open Finset
variable {m : ℝ}


variable {G K r : ℝ}

def energyCost (θ m G K : ℝ) := G^2 + Real.exp θ * (2/m^2 + 4/m^4*K)

def comparisonCost (θ m G K : ℝ) :=
  4/m^2 * (K/m^2 + 4*(1+1/θ)*energyCost θ m G K)

theorem rate_energy_of_bound {v : ℝ} (hr : 1 ≤ r)
    (hv : v ≤ K * (r^2/N)) (hh : hs (error w β a) ≤ G*r/N) :
    hs (error w β a)^2 + Real.exp (β*a)*(2*(1/(N:ℝ))^2/m^2 + 4*(1/N)/m^4*v) ≤
      energyCost (β*a) m G K * (r/N)^2 := by
  have h₁ : 2*(1/(N:ℝ))^2/m^2 ≤ 2/m^2*(r/N)^2 := by
    rw [div_pow r]
    calc
      _ = 2/m^2 * (1/(N:ℝ)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (one_le_pow₀ hr) (sq_nonneg _)) (by positivity)
  have h₂ : 4*(1/(N:ℝ))/m^4*v ≤ 4/m^4*K*(r/N)^2 := by
    apply (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 4*(1/(N:ℝ))/m^4)).trans_eq
    ring
  have h₃ := pow_le_pow_left₀ hs_nonneg hh 2
  apply (add_le_add h₃ (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    (Real.exp_pos (β*a)).le)).trans_eq
  rw [energyCost]
  ring

theorem rate_energy (f : w.Frame) (hr : 1 ≤ r)
    (hv : variance f β m ≤ K * (r^2/N)) (hh : hs (error w β a) ≤ G*r/N) :
    energy f β a m (1/N) ≤ energyCost (β*a) m G K * (r/N)^2 :=
  rate_energy_of_bound hr hv hh

theorem rate_distance_of_bound {θ E v : ℝ} (hn : 0 < N) (hθ : 0 < θ)
    (hv : v ≤ K * (r^2/N))
    (he : E ≤ energyCost θ m G K * (r/N)^2) :
    4/m^2 * (v/m^2 + 4*pathCost N θ*E) ≤ comparisonCost θ m G K * (r^2/N) := by
  have hp : 0 ≤ pathCost N θ := by unfold pathCost; positivity
  have hu := add_le_add (div_le_div_of_nonneg_right hv (sq_nonneg m))
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*pathCost N θ))
  apply (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 4/m^2)).trans_eq
  rw [comparisonCost,pathCost]
  field_simp

theorem rate_distance {f : w.Frame} (hf : Lattice f) (hn : 0 < N)
    (hβ : 0 < β) (ha : 0 < a) (hm : 0 < m) (hr : 1 ≤ r)
    (hd : ‖star w.A*w.A-w.A*star w.A‖ ≤ 1/(N:ℝ))
    (hv : variance f β m ≤ K * (r^2/N)) (hh : hs (error w β a) ≤ G*r/N) :
    distance f β a ≤ comparisonCost (β*a) m G K * (r^2/N) := by
  exact (compare_mass hf hn hβ ha hm hd).trans
    (rate_distance_of_bound hn (mul_pos hβ ha) hv (rate_energy f hr hv hh))


end Squeezing.GraphEnergy.Gaussian.Balance
