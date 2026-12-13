module

public import Squeezing.GraphEnergyGaussianBalanceRecurrence
public import Squeezing.TiltedSpinGaussian

@[expose] public section

/-!
# All charge moments and their continuum limits

The recurrence gives a quantitative comparison with the Gaussian moments
already used for tilted spins. The final estimate combines the lattice
spacing error with the weighted charge-law estimate on an easy-plane graph.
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
variable {P : Mat N} {J Jz c : ℝ}
variable {θ : ℝ}


def continuumCost (θ : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | k+2 => (recurrenceCost θ k + ((k:ℝ)+1)*continuumCost θ k)/θ

theorem continuum (hn : 0 < N) (ht : 0 < θ) (k : ℕ) :
    |gaussianAverage N θ k - TiltedSpin.gaussian (1/θ) k| ≤ continuumCost θ k * step N := by
  induction k using Nat.twoStepInduction with
  | zero => simp [gaussian_zero,TiltedSpin.gaussian,continuumCost]
  | one => simp [gaussian_first,TiltedSpin.gaussian,continuumCost]
  | more k ih _ =>
    rw [continuumCost,TiltedSpin.gaussian]
    apply (mul_le_mul_iff_right₀ ht).mp
    rw [←mul_assoc,mul_div_cancel₀ _ ht.ne']
    have he : θ*(gaussianAverage N θ (k+2) -
        ((k:ℝ)+1)*(1/θ)*TiltedSpin.gaussian (1/θ) k) =
      (θ*gaussianAverage N θ (k+2)-((k:ℝ)+1)*gaussianAverage N θ k) +
        ((k:ℝ)+1)*(gaussianAverage N θ k-TiltedSpin.gaussian (1/θ) k) := by
      field_simp
      ring
    rw [←abs_of_pos ht,←abs_mul,abs_of_pos ht,he]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)+1),
      add_mul (recurrenceCost θ k),mul_assoc ((k:ℝ)+1)]
    exact add_le_add (recurrence hn ht k) (mul_le_mul_of_nonneg_left ih (by positivity))

def priceMoment (P : Mat N) (J Jz β c m : ℝ) (k : ℕ) :=
  weightedCost P J Jz β c m k + continuumCost (β*(J-Jz)) k * step N

theorem graph_moment_error (f : (system J Jz P).Frame)
    (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) (hm : Phase (β*J/2) m) (h₀ : 0 < m) (k : ℕ) :
    |moment f β k - TiltedSpin.gaussian (1/(β*(J-Jz))) k| ≤ priceMoment P J Jz β c m k :=
  (abs_sub_le _ (gaussianAverage N (β*(J-Jz)) k) _).trans
    (add_le_add (graph_moments f h hg hn hc hβ hz hj hm h₀ k)
      (continuum hn (mul_pos hβ (sub_pos.mpr hj)) k))


end Squeezing.GraphEnergy.Gaussian.Balance
