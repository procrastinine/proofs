module

public import Squeezing.GraphEnergyGaussianBalanceInterval
public import Squeezing.GraphEnergyGaussianBalanceRecursion

@[expose] public section

/-!
# Gaussian comparison for square-root densities

Dividing by the discrete Gaussian amplitude turns the tilted difference
between adjacent charges into an ordinary derivative on the lattice.
The Poincaré inequality controls deviation from a constant multiple of
that amplitude.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

open Finset
variable {n N : ℕ} {C θ d : ℝ}
variable {β a : ℝ}


def amplitude (N : ℕ) (θ : ℝ) (j : ℕ) := bell N θ (site N j)

def anchor (N : ℕ) (θ : ℝ) (x : ℕ → ℝ) := x (N/2) / amplitude N θ (N/2)

def gradient (N : ℕ) (β a : ℝ) (x : ℕ → ℝ) (j : ℕ) :=
  x j - slope N β a (site N j) * x (j+1)

theorem amplitude_pos (N : ℕ) (θ : ℝ) (j : ℕ) : 0 < amplitude N θ j :=
  bell_pos _ _ _

theorem amplitude_ratio (N : ℕ) (β a : ℝ) (j : ℕ) :
    amplitude N (β*a) j = slope N β a (site N j) * amplitude N (β*a) (j+1) := by
  rw [amplitude,amplitude,site_next,bell_recursion,slope,shift_eq]
  congr 2
  ring

theorem gradient_eq (N : ℕ) (β a : ℝ) (x : ℕ → ℝ) (i : ℕ) :
    let u := fun j => x j / amplitude N (β*a) j
    weight N (β*a) (site N i) * (u (i+1) - u i)^2 = gradient N β a x i ^ 2 := by
  change amplitude N (β*a) i ^ 2 * (_ - _)^2 = _
  rw [sub_sq_comm,←mul_pow,mul_sub,
    mul_div_cancel₀ _ (amplitude_pos _ _ _).ne',amplitude_ratio N β a i,mul_assoc,
    mul_div_cancel₀ _ (amplitude_pos _ _ _).ne']
  rfl

theorem anchored (hn : 0 < N) (ht : 0 < β*a) (x : ℕ → ℝ) :
    (∑ i ∈ range (N+1), (x i - anchor N (β*a) x * amplitude N (β*a) i)^2) ≤
      pathCost N (β*a) * ∑ i ∈ range N, gradient N β a x i ^ 2 := by
  let u := fun j => x j / amplitude N (β*a) j
  have he (i : ℕ) : weight N (β*a) (site N i) * (u i-u (N/2))^2 =
      (x i - anchor N (β*a) x * amplitude N (β*a) i)^2 := by
    change amplitude N (β*a) i ^ 2 * (x i / amplitude N (β*a) i - anchor N (β*a) x)^2 = _
    rw [←mul_pow,mul_sub,mul_div_cancel₀ _ (amplitude_pos _ _ _).ne',mul_comm]
  have h := poincare hn ht u
  simp_rw [he] at h
  exact h.trans_eq (congrArg (pathCost N (β*a) * ·)
    (sum_congr rfl fun i _ => gradient_eq N β a x i))


end Squeezing.GraphEnergy.Gaussian.Balance
