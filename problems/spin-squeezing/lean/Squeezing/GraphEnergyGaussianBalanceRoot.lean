module

public import Squeezing.GraphEnergyGaussianBalanceRotor

@[expose] public section

/-!
# Transport of the Gibbs square root

In a simultaneous basis of energy and charge eigenvectors, subtracting
the drift due to the quadratic energy leaves the fluctuation commutator.
Each matrix element controls the error of transporting the Gibbs square
root between adjacent charge sectors.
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


def tilt (w : Magnet N) (β a : ℝ) := Velocity.expo (band w a) ((β/2:ℝ):ℂ)

def error (w : Magnet N) (β a : ℝ) :=
  w.A * gibbsRoot w.H β - gibbsRoot w.H β * w.A * tilt w β a

def minor (f : w.Frame) (β a : ℝ) (i j : f.ι) :=
  Real.sqrt (f.prob β i)-Real.sqrt (f.prob β j)*Real.exp (β*shift N a (f.charge i)/2)

theorem root_diagonal (f : w.Frame) (β : ℝ) (i : f.ι) :
    gibbsRoot w.H β (f.B i) = (Real.sqrt (f.prob β i):ℂ) • f.B i :=
  root_level f.hE β i

theorem tilt_diagonal (f : w.Frame) (β a : ℝ) (i : f.ι) :
    tilt w β a (f.B i) = (Real.exp (β*shift N a (f.charge i)/2):ℂ) • f.B i := by
  rw [tilt,Velocity.expo_level (band_level f a i),div_mul_eq_mul_div]

theorem error_entry (f : w.Frame) (β a : ℝ) (i j : f.ι) :
    f.entry (error w β a) i j = (minor f β a i j:ℂ) * f.entry w.A i j := by
  have hs : ⟪gibbsRoot w.H β (f.B j),w.A (f.B i)⟫_ℂ =
      ⟪f.B j,gibbsRoot w.H β (w.A (f.B i))⟫_ℂ := root_symmetric w.hH _ _
  change ⟪f.B j,w.A (gibbsRoot w.H β (f.B i)) -
    gibbsRoot w.H β (w.A (tilt w β a (f.B i)))⟫_ℂ = _
  rw [inner_sub_right,root_diagonal f,tilt_diagonal f,map_smul,map_smul,map_smul,
    inner_smul_right,inner_smul_right,←hs,root_diagonal f,inner_smul_left,
    Complex.conj_ofReal,minor,Complex.ofReal_sub,Complex.ofReal_mul,sub_mul,
    mul_comm _ (Real.exp _:ℂ),mul_assoc]
  rfl

theorem error_square (f : w.Frame) (β a : ℝ) :
    hs (error w β a)^2 =
      ∑ i, ∑ j, minor f β a i j ^ 2 * f.strength i j := by
  rw [hs_entries f.B]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change ‖f.entry (error w β a) i j‖^2 = _
  rw [error_entry,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rfl

theorem error_bound (f : w.Frame) (hβ : 0 ≤ β) (hD : 0 ≤ D)
    (hd : ∀ i, shift N a (f.charge i) ≤ D) :
    hs (error w β a)^2 ≤ price β D ^ 2 * gibbs w.H (Magnet.width (remainder w a)) β := by
  rw [error_square f,f.symmetrized,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [remainder_entry,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have ht := ratio_tilted hβ (f.prob_pos β i).le (f.prob_pos β j).le
    (f.ratio β i j) hD (hd i)
  apply (mul_le_mul_of_nonneg_right ht (sq_nonneg (‖f.entry w.A i j‖))).trans_eq
  ring


end Squeezing.GraphEnergy.Gaussian.Balance
