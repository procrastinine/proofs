module

public import Squeezing.GraphEnergyGaussianBalanceScalar

@[expose] public section

/-!
# A weighted Poincaré inequality on a finite path

A tail condition on consecutive weights bounds the cost of subtracting
the value at the first vertex. The path length from zero appears in
Cauchy–Schwarz. Discrete summation by parts removes that factor.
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


def variation (v : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, (v (i+1)-v i)^2

theorem variation_nonneg (v : ℕ → ℝ) (n : ℕ) : 0 ≤ variation v n :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem path_length (v : ℕ → ℝ) (n : ℕ) :
    (v n - v 0)^2 ≤ (n:ℝ)*variation v n := by
  have h := sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1:ℝ)) (fun i => v (i+1)-v i)
  simp only [one_mul,sum_range_sub v] at h
  simpa [variation] using h

theorem path_partial {W : ℕ → ℝ} (hW : ∀ i, 0 ≤ W i) (v : ℕ → ℝ)
    (h : ∀ i < n, (i:ℝ)*W i ≤ C*(W i-W (i+1))) :
    (∑ i ∈ range n, W i*(v i-v 0)^2) + C*W n*variation v n ≤
      C * ∑ i ∈ range n, W (i+1)*(v (i+1)-v i)^2 := by
  induction n with
  | zero => simp [variation]
  | succ n ih =>
    have hp := mul_le_mul_of_nonneg_left (path_length v n) (hW n)
    have he := mul_le_mul_of_nonneg_right (h n (Nat.lt_succ_self _)) (variation_nonneg v n)
    have hv : variation v (n+1) = variation v n + (v (n+1)-v n)^2 := sum_range_succ _ _
    rw [sum_range_succ,sum_range_succ,hv]
    linarith only [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),hp,he]

theorem path {W : ℕ → ℝ} (hW : ∀ i, 0 ≤ W i) (v : ℕ → ℝ) (hC : 0 ≤ C)
    (h : ∀ i ≤ n, (i:ℝ)*W i ≤ C*(W i-W (i+1))) :
    (∑ i ∈ range (n+1), W i*(v i-v 0)^2) ≤
      C * ∑ i ∈ range n, W (i+1)*(v (i+1)-v i)^2 := by
  have hp := mul_le_mul_of_nonneg_left (path_length v n) (hW n)
  have he := mul_le_mul_of_nonneg_right (h n le_rfl) (variation_nonneg v n)
  have hx := mul_nonneg (mul_nonneg hC (hW (n+1))) (variation_nonneg v n)
  rw [sum_range_succ]
  linarith only [path_partial hW v (fun i hi => h i (le_of_lt hi)),hp,he,hx]


end Squeezing.GraphEnergy.Gaussian.Balance
