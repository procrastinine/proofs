module

public import Squeezing.GraphEnergyGaussianBalanceTests

@[expose] public section

/-!
# Discrete integration by parts for Gaussian moments

Taking the backward difference of the polynomial and the forward
difference of the weight avoids a mixed error term. Both errors are
of second order in the lattice spacing.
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


def polyPrice : ℕ → ℝ
  | 0 => 0
  | k+1 => polyPrice k + ((k:ℝ)+1)

theorem growth_one (x : ℝ) : 1 ≤ growth x := le_add_of_nonneg_right (abs_nonneg _)

theorem growth_abs (x : ℝ) : |x| ≤ growth x := le_add_of_nonneg_left zero_le_one

theorem polyPrice_nonneg (k : ℕ) : 0 ≤ polyPrice k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [polyPrice]; positivity

theorem backward {x δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1) (k : ℕ) :
    |x^(k+1)-(x-δ)^(k+1)-δ*((k:ℝ)+1)*x^k| ≤
      polyPrice k*δ^2*growth x^k := by
  induction k with
  | zero => simp [polyPrice]
  | succ k ih =>
    have hv : |x-δ| ≤ growth x := by
      apply (abs_sub _ _).trans
      rw [abs_of_pos hδ,growth,add_comm]
      exact add_le_add_left hu _
    have he : x^(k+1+1)-(x-δ)^(k+1+1)-δ*((↑(k+1):ℝ)+1)*x^(k+1) =
        (x-δ)*(x^(k+1)-(x-δ)^(k+1)-δ*((k:ℝ)+1)*x^k) - ((k:ℝ)+1)*δ^2*x^k := by
      push_cast
      ring
    rw [he]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul (((k:ℝ)+1)*δ^2),abs_pow,abs_of_nonneg (by positivity :
      0 ≤ ((k:ℝ)+1)*δ^2)]
    have hg := growth_one x
    have hp := polyPrice_nonneg k
    have hx := pow_le_pow_left₀ (abs_nonneg x) (growth_abs x) k
    have hq := hx.trans (pow_le_pow_right₀ hg (show k ≤ k+1 from Nat.le_succ k))
    apply (add_le_add (mul_le_mul hv ih (abs_nonneg _) (growth_pos _).le)
      (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ ((k:ℝ)+1)*δ^2))).trans_eq
    rw [polyPrice]
    ring

def argument (θ x δ : ℝ) := θ*δ*(x+δ/2)

theorem argument_square {x δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1) (θ : ℝ) :
    argument θ x δ ^ 2 ≤ θ^2 * δ^2 * growth x^2 := by
  have hx : |x+δ/2| ≤ growth x := by
    apply (abs_add_le _ _).trans
    rw [abs_of_pos (half_pos hδ),growth]
    linarith
  rw [argument,mul_pow,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hx 2

theorem weight_forward {x δ p q : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : 0 < θ)
    (he : q = p*Real.exp (-argument θ x δ)) (hb : q ≤ Real.exp θ*p) :
    |θ*δ*x*p-(p-q)| ≤ ((1+Real.exp θ)*θ^2+θ/2)*δ^2*p*growth x^2 := by
  have hh := (exp_gap hp hq he).trans (mul_le_mul (add_le_add_right hb p)
    (argument_square (x:=x) hδ hu θ) (sq_nonneg _) (by positivity))
  have hr : θ*δ*x*p-(p-q) = argument θ x δ*p-(p-q)-θ/2*δ^2*p := by
    rw [argument]
    ring
  rw [hr]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (by positivity : 0 ≤ θ/2*δ^2*p)]
  have hi := mul_le_mul_of_nonneg_left (one_le_pow₀ (growth_one x) (n:=2))
    (by positivity : 0 ≤ θ/2*δ^2*p)
  linarith only [hh,hi]


end Squeezing.GraphEnergy.Gaussian.Balance
