module

public import Squeezing.GraphEnergyGaussianBalanceEdge

@[expose] public section

/-!
# The two boundary terms of the Gaussian recurrence

At each endpoint the normalized charge has squared magnitude N/4.
Two extra powers of charge therefore bound both boundary terms by a
constant times the reciprocal volume.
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


def flux (N : ℕ) (θ : ℝ) (k i : ℕ) :=
  probability N θ i * (coordinate N i - step N)^(k+1)

theorem endpoint_square (hn : 0 < N) {i : ℕ} (hi : i=0 ∨ i=N) :
    4 * step N ^2 * coordinate N i ^ 2 = 1 := by
  rw [coordinate,mul_pow,site]
  have hh := congrArg (fun x : ℝ => x^2) (step_normal hn)
  rcases hi with rfl|rfl <;> push_cast <;> linarith only [hh]

theorem endpoint (hn : 0 < N) (ht : 0 < θ) (k : ℕ)
    {i : ℕ} (hi : i=0 ∨ i=N) {x : ℝ} (hx : |x| ≤ growth (coordinate N i)) :
    probability N θ i * |x|^(k+1) ≤ 4 * step N ^2 * momentBound θ (k+3) := by
  have hm : i ∈ range (N+1) := mem_range.mpr (by omega)
  have hh := (single_le_sum (s:=range (N+1))
    (f:=fun j => probability N θ j * (growth (coordinate N j)^(k+3))^2)
    (fun j _ => mul_nonneg (probability_nonneg _ _ _) (sq_nonneg _)) hm).trans
    (gaussian_growth hn ht (k+3))
  have hy : coordinate N i ^2 * |x|^(k+1) ≤ (growth (coordinate N i)^(k+3))^2 := by
    rw [←sq_abs (coordinate N i)]
    apply (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (growth_abs _) 2)
      (pow_le_pow_left₀ (abs_nonneg _) hx (k+1)) (by positivity) (sq_nonneg _)).trans
    rw [←pow_add,←pow_mul]
    exact pow_le_pow_right₀ (growth_one _) (by omega)
  have hu := (mul_le_mul_of_nonneg_left hy (probability_nonneg N θ i)).trans hh
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 4*step N ^2))
  rw [show 4 * step N ^ 2 * (probability N θ i * (coordinate N i ^ 2 * |x| ^ (k+1))) =
    4 * step N ^2 * coordinate N i ^2 * (probability N θ i * |x|^(k+1)) by ring,
    endpoint_square hn hi,one_mul]

theorem boundary_flux (hn : 0 < N) (ht : 0 < θ) (k : ℕ) :
    |flux N θ k (N+1)-flux N θ k 0| ≤
      (1+Real.exp θ)*4*step N ^ 2 * momentBound θ (k+3) := by
  have h₀ : |coordinate N 0 - step N| ≤ growth (coordinate N 0) := by
    apply (abs_sub _ _).trans
    rw [abs_of_pos (step_pos hn),growth,add_comm]
    exact add_le_add_left (step_le hn) _
  have h₁ := endpoint hn ht k (Or.inl rfl : (0:ℕ)=0 ∨ 0=N) h₀
  have h₂ := endpoint hn ht k (Or.inr rfl : N=0 ∨ N=N) (growth_abs (coordinate N N))
  have h₃ := mul_le_mul_of_nonneg_right (probability_move hn ht N)
    (pow_nonneg (abs_nonneg (coordinate N N)) (k+1))
  apply (abs_sub _ _).trans
  rw [flux,flux,coordinate_next,add_sub_cancel_right,abs_mul,
    abs_mul (probability N θ 0),abs_of_nonneg (probability_nonneg _ _ _),
    abs_of_nonneg (probability_nonneg N θ 0),abs_pow,abs_pow]
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_left h₂ (Real.exp_pos θ).le]


end Squeezing.GraphEnergy.Gaussian.Balance
