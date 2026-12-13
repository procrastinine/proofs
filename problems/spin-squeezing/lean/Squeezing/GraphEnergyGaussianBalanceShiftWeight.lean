module

public import Squeezing.GraphEnergyGaussianBalanceSecondDistance

@[expose] public section

/-!
# Two additional powers of charge in the comparison

Applying the cutoff inequality after multiplying the probabilities
by the squared charge leaves only the excess degree in the cutoff
factor. The physical charge tail absorbs the two additional powers
at half the exponential parameter.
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


theorem absorb_square (hz : 0 < z) (x t : ℝ) :
    x^2*Real.exp (z/2*x^2-t) ≤ 2/z*Real.exp (z*x^2-t) := by
  have h : z/2*x^2 ≤ Real.exp (z/2*x^2) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hh := mul_le_mul_of_nonneg_right h (Real.exp_pos (z/2*x^2-t)).le
  rw [←Real.exp_add,show z/2*x^2+(z/2*x^2-t)=z*x^2-t by ring] at hh
  rw [div_mul_eq_mul_div 2 z _,le_div_iff₀ hz]
  linarith only [hh]

theorem shifted_one {r p g : ℝ} (hn : 0 < N) (hz : 0 < z) (hr : Real.log N ≤ r)
    (hr' : 0 ≤ r) (hx : |x| ≤ N) (k : ℕ) (D : ℝ)
    (hp : 0 ≤ p) (hg : 0 ≤ g) :
    |p-g^2| * |x|^(k+2) ≤ 2*(g*|x|^(k+2)*|Real.sqrt p-g|) +
      Real.sqrt (cutoff k D (z/2)*r)^k*(x^2*(Real.sqrt p-g)^2) +
      (2/z/N)*(p*Real.exp (z*x^2-D*r)) := by
  have hh := weighted_one hn (half_pos hz) hr hr' hx k D
    (mul_nonneg hp (sq_nonneg x)) (mul_nonneg hg (abs_nonneg x))
  rw [Real.sqrt_mul hp,Real.sqrt_sq_eq_abs,←sub_mul,mul_pow,sq_abs,←sub_mul,
    abs_mul,abs_of_nonneg (sq_nonneg x),abs_mul,abs_abs,mul_pow,sq_abs] at hh
  rw [pow_add,sq_abs]
  apply le_trans _ (hh.trans ?_)
  · exact le_of_eq (by ring)
  have ht := mul_le_mul_of_nonneg_left (absorb_square hz x (D*r))
    (by positivity : 0 ≤ (1/(N:ℝ))*p)
  have hl : g * |x| * |x|^k * (|Real.sqrt p-g| * |x|) =
      g*(|x|^k*x^2)*|Real.sqrt p-g| := by
    rw [←sq_abs x]
    ring
  rw [hl,mul_comm ((Real.sqrt p-g)^2) (x^2)]
  refine add_le_add le_rfl ?_
  convert ht using 1 <;> ring


end Squeezing.GraphEnergy.Gaussian.Balance
