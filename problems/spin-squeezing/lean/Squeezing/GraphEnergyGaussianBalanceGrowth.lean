module

public import Squeezing.GraphEnergyGaussianBalanceFinite

@[expose] public section

/-!
# Polynomial tests of the discrete Gaussian

The same lattice Poincaré bound also controls moments of each fixed
degree. On the normalized charge scale, a forward difference of a
polynomial of degree k + 1 costs one lattice spacing times a polynomial
of degree k.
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


def coordinate (N i : ℕ) := step N * site N i

def growth (x : ℝ) := 1+|x|

def lip (k : ℕ) := ((k:ℝ)+1)*2^k

def probability (N : ℕ) (θ : ℝ) (i : ℕ) := gaussian N θ i ^ 2

theorem probability_nonneg (N : ℕ) (θ : ℝ) (i : ℕ) : 0 ≤ probability N θ i := sq_nonneg _

theorem probability_sum (N : ℕ) (θ : ℝ) :
    ∑ i ∈ range (N+1), probability N θ i = 1 := gaussian_unit _ _

theorem coordinate_next (N i : ℕ) :
    coordinate N (i+1) = coordinate N i + step N := by
  rw [coordinate,site_next,mul_add,mul_one]
  rfl

theorem growth_pos (x : ℝ) : 0 < growth x := by unfold growth; positivity

theorem growth_anchor (hn : 0 < N) : growth (coordinate N (N/2)) ≤ 2 := by
  have hv : |site N (N/2)| ≤ 1 := abs_le.mpr
    ⟨by linarith only [(site_offset N).1],by linarith only [(site_offset N).2]⟩
  rw [growth,coordinate,abs_mul,abs_of_pos (step_pos hn)]
  linarith only [mul_le_mul (step_le hn) hv (abs_nonneg _) zero_le_one]

theorem growth_move (hn : 0 < N) (i k : ℕ) :
    |growth (coordinate N (i+1))^(k+1)-growth (coordinate N i)^(k+1)| ≤
      step N * lip k * growth (coordinate N i)^k := by
  let x := coordinate N i
  have hδ := step_pos hn
  have hh : |growth (x+step N) - growth x| ≤ step N := by
    rw [growth,growth,add_sub_add_left_eq_sub]
    apply (abs_abs_sub_abs_le _ _).trans
    rw [add_sub_cancel_left,abs_of_pos hδ]
  have hm : max |growth (x+step N)| |growth x| ≤ 2*growth x := by
    rw [abs_of_pos (growth_pos _),abs_of_pos (growth_pos _)]
    have hx : 1 ≤ growth x := le_add_of_nonneg_right (abs_nonneg _)
    exact max_le (by linarith only [(abs_le.mp hh).2,step_le hn,hx]) (by linarith only [hx])
  rw [coordinate_next]
  apply (abs_pow_sub_pow_le _ _ _).trans
  rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  apply (mul_le_mul (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (k:ℝ)+1))
    (pow_le_pow_left₀ ((abs_nonneg _).trans (le_max_right _ _)) hm k)
    (by positivity) (by positivity)).trans_eq
  rw [lip,mul_pow]
  ring

theorem probability_poincare (hn : 0 < N) (ht : 0 < θ) (v : ℕ → ℝ) :
    (∑ i ∈ range (N+1), probability N θ i*(v i-v (N/2))^2) ≤
      pathCost N θ * ∑ i ∈ range N, probability N θ i*(v (i+1)-v i)^2 := by
  have he (i : ℕ) : probability N θ i =
      (length N (amplitude N θ)^2)⁻¹ * weight N θ (site N i) := by
    rw [probability,gaussian,div_pow,div_eq_inv_mul]
    rfl
  simp only [he,mul_assoc,←mul_sum]
  rw [mul_left_comm (pathCost N θ)]
  exact mul_le_mul_of_nonneg_left (poincare hn ht v) (by positivity)


end Squeezing.GraphEnergy.Gaussian.Balance
