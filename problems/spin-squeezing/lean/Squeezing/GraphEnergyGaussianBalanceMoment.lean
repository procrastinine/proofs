module

public import Squeezing.GraphEnergyGaussianBalanceGrowth

@[expose] public section

/-!
# Uniform polynomial moments without a continuum limit

Applying the path estimate to powers of one plus the absolute charge
produces a recursion in which the volume factor cancels the square of
the lattice spacing.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

open Finset
variable {N k : ℕ} {θ K r z D : ℝ}


def momentBound (θ : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => 2*((1+1/θ)*lip k^2*momentBound θ k + (2^(k+1))^2)

theorem path_cost_step (hn : 0 < N) (θ : ℝ) :
    pathCost N θ * step N ^2 = 1+1/θ := by
  rw [pathCost,step_sq,add_mul,mul_inv_cancel₀ (by positivity : (N:ℝ) ≠ 0)]
  congr 1
  rw [div_mul_eq_mul_div,mul_inv_cancel₀ (by positivity : (N:ℝ) ≠ 0)]

theorem growth_move_sum (hn : 0 < N) (θ : ℝ) (k : ℕ) :
    let v := fun i => growth (coordinate N i)
    (∑ i ∈ range N, probability N θ i * (v (i+1)^(k+1) - v i^(k+1))^2) ≤
      (step N * lip k)^2 * ∑ i ∈ range (N+1), probability N θ i * (v i ^ k)^2 := by
  dsimp only
  rw [sum_range_succ (n:=N),mul_add]
  apply le_add_of_le_of_nonneg _ (mul_nonneg (sq_nonneg _)
    (mul_nonneg (probability_nonneg _ _ _) (sq_nonneg _)))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hh := pow_le_pow_left₀ (abs_nonneg _) (growth_move hn i k) 2
  rw [sq_abs,mul_pow] at hh
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hh (probability_nonneg _ _ _)

theorem mean_square (hn : 0 < N) (ht : 0 < θ) (v : ℕ → ℝ) :
    (∑ i ∈ range (N+1), probability N θ i*(v i)^2) ≤
      2*(pathCost N θ * (∑ i ∈ range N, probability N θ i*(v (i+1)-v i)^2) +
        v (N/2)^2) := by
  have hh (i : ℕ) : v i ^ 2 ≤ 2*((v i-v (N/2))^2+v (N/2)^2) := by
    nlinarith only [sq_nonneg (v i-2*v (N/2))]
  apply (sum_le_sum (s:=range (N+1)) fun i _ =>
    mul_le_mul_of_nonneg_left (hh i) (probability_nonneg N θ i)).trans
  simp only [mul_left_comm (probability N θ _) 2,←mul_sum,mul_add,sum_add_distrib,
    ←sum_mul,probability_sum,one_mul]
  linarith only [probability_poincare hn ht v]

theorem gaussian_growth (hn : 0 < N) (ht : 0 < θ) (k : ℕ) :
    (∑ i ∈ range (N+1), probability N θ i*(growth (coordinate N i)^k)^2) ≤
      momentBound θ k := by
  induction k with
  | zero => simp only [pow_zero,one_pow,mul_one,probability_sum,momentBound,le_refl]
  | succ k ih =>
    have hp : 0 ≤ pathCost N θ := by unfold pathCost; positivity
    apply (mean_square hn ht (fun i => growth (coordinate N i)^(k+1))).trans
    rw [momentBound]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine add_le_add ?_ (pow_le_pow_left₀ (pow_nonneg (growth_pos _).le _)
      (pow_le_pow_left₀ (growth_pos _).le (growth_anchor hn) _) _)
    apply (mul_le_mul_of_nonneg_left (growth_move_sum hn θ k) hp).trans
    rw [←mul_assoc,mul_pow,←mul_assoc,path_cost_step hn]
    exact mul_le_mul_of_nonneg_left ih (by positivity)

theorem gaussian_moment (hn : 0 < N) (ht : 0 < θ) (k : ℕ) :
    (∑ i ∈ range (N+1), probability N θ i*(coordinate N i^k)^2) ≤
      momentBound θ k := by
  apply le_trans _ (gaussian_growth hn ht k)
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (probability_nonneg _ _ _)
  rw [←sq_abs,abs_pow]
  exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _)
    (le_add_of_nonneg_left zero_le_one) _) _


end Squeezing.GraphEnergy.Gaussian.Balance
