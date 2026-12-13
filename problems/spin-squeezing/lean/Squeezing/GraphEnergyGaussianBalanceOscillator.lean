module

public import Squeezing.GraphEnergyGaussianBalancePotential

@[expose] public section

/-!
# A discrete oscillator bound

For the centered interval of charges, both missing boundary edges
contribute with the favorable sign. Completing squares therefore
controls a second charge moment of any residual by its gradient
and its unweighted norm.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

open Finset
variable {N i k : ℕ} {θ x y t z β a : ℝ}


theorem potential_sum (ht : 0 < β*a) (x : ℕ → ℝ) :
    (∑ i ∈ range (N+1), potential N (β*a) i * x i^2) ≤
      ∑ i ∈ range N, gradient N β a x i ^ 2 := by
  let p := halfEdge N (β*a)
  let L := fun i => (1-p (i+1))*x i^2
  let R := fun i => (p i^2-p i)*x i^2
  have hL : L N ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    apply sub_nonpos.mpr
    apply Real.one_le_exp_iff.mpr
    rw [site_next,site]
    exact mul_nonneg (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  have hR : R 0 ≤ 0 := by
    have h₁ : p 0 ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      rw [site,Nat.cast_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (by linarith [Nat.cast_nonneg (α:=ℝ) N])
    have h₀ : 0 ≤ p 0 := (Real.exp_pos _).le
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (by nlinarith only [h₀,h₁])) (sq_nonneg _)
  have he (i : ℕ) : L i + R (i+1) ≤ gradient N β a x i ^2 := by
    have hp : 0 ≤ p (i+1) := (Real.exp_pos _).le
    rw [gradient,←halfEdge_next]
    unfold L R p at *
    linarith only [mul_nonneg hp (sq_nonneg (x i - x (i+1)))]
  have ha := sum_le_sum (s:=range N) fun i _ => he i
  have hv (i : ℕ) : potential N (β*a) i * x i^2 = L i + R i := add_mul _ _ _
  simp_rw [hv]
  rw [sum_add_distrib,sum_range_succ L,sum_range_succ' R]
  rw [sum_add_distrib] at ha
  linarith only [ha,hL,hR]

theorem oscillator (hn : 0 < N) (ht : 0 < β*a) (x : ℕ → ℝ) :
    stiffness (β*a) * (∑ i ∈ range (N+1), coordinate N i^2 * x i^2) ≤
      N*(∑ i ∈ range N, gradient N β a x i ^ 2) +
        allowance (β*a) * (∑ i ∈ range (N+1), x i^2) := by
  have hh := sum_le_sum (s:=range (N+1)) fun i hi =>
    mul_le_mul_of_nonneg_right (potential_lower hn ht hi) (sq_nonneg (x i))
  simp only [add_mul,mul_assoc,sum_add_distrib,←mul_sum] at hh
  exact hh.trans (add_le_add
    (mul_le_mul_of_nonneg_left (potential_sum ht x) (Nat.cast_nonneg _)) le_rfl)

theorem gradient_center (N : ℕ) (β a d : ℝ) (x : ℕ → ℝ) (i : ℕ) :
    gradient N β a (fun j => x j-d*gaussian N (β*a) j) i = gradient N β a x i := by
  simp only [gradient,gaussian]
  rw [amplitude_ratio N β a i]
  ring


end Squeezing.GraphEnergy.Gaussian.Balance
