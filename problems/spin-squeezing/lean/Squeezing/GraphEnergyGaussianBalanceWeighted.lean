module

public import Squeezing.GraphEnergyGaussianBalanceCut

@[expose] public section

/-!
# Weighted total variation of the charge law

The square-root error enters linearly with a Gaussian moment factor.
Only the quadratic term is multiplied by a power of the cutoff. The
exterior contribution is bounded by the reciprocal of the volume.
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
variable {k : ℕ} {r z D' : ℝ}


def weighted (f : w.Frame) (β a : ℝ) (k : ℕ) :=
  ∑ i ∈ range (N+1), |mass f β (site N i)-probability N (β*a) i| * |coordinate N i|^k

def testCost (N k : ℕ) (θ d D z r : ℝ) :=
  2*Real.sqrt (momentBound θ k*d) + Real.sqrt (cutoff k D z*r)^k*d + 1/N

theorem distance_nonneg (f : w.Frame) (β a : ℝ) : 0 ≤ distance f β a :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem momentBound_nonneg (hn : 0 < N) (ht : 0 < D') (k : ℕ) : 0 ≤ momentBound D' k :=
  le_trans (sum_nonneg fun _ _ => mul_nonneg (probability_nonneg _ _ _) (sq_nonneg _))
    (gaussian_moment hn ht k)

theorem linear_cost (f : w.Frame) (hn : 0 < N) (ht : 0 < β*a) (k : ℕ) :
    (∑ i ∈ range (N+1), gaussian N (β*a) i * |coordinate N i|^k *
      |rootMass f β i-gaussian N (β*a) i|) ≤ Real.sqrt (momentBound (β*a) k*distance f β a) := by
  apply Real.le_sqrt_of_sq_le
  apply (sum_mul_sq_le_sq_mul_sq (range (N+1))
    (fun i => gaussian N (β*a) i * |coordinate N i|^k)
    (fun i => |rootMass f β i-gaussian N (β*a) i|)).trans
  have h₀ (x : ℝ) : |x^2| = x^2 := abs_of_nonneg (sq_nonneg x)
  simp only [mul_pow,←abs_pow,h₀]
  exact mul_le_mul_of_nonneg_right (gaussian_moment hn ht k) (distance_nonneg f β a)

theorem exponential_cost {f : w.Frame} (hf : Lattice f)
    (he : ∑ i, f.prob β i * Real.exp (z * charge f i ^ 2) ≤ Real.exp (D*r)) :
    ∑ i ∈ range (N+1), mass f β (site N i)*Real.exp (z*coordinate N i^2-D*r) ≤ 1 := by
  have hs := sector_sum hf β (fun x => Real.exp (z*(step N*x)^2))
  simp only [Real.exp_sub,←mul_div_assoc,←sum_div,coordinate,hs]
  rw [div_le_one (Real.exp_pos _)]
  exact he

theorem weighted_bound {f : w.Frame} (hf : Lattice f) (hn : 0 < N)
    (ht : 0 < β*a) (hz : 0 < z) (hr : Real.log N ≤ r) (hr' : 0 ≤ r)
    (he : ∑ i, f.prob β i * Real.exp (z * charge f i ^ 2) ≤ Real.exp (D*r)) (k : ℕ) :
    weighted f β a k ≤ testCost N k (β*a) (distance f β a) D z r := by
  apply (sum_le_sum (s:=range (N+1)) fun i hi => weighted_one hn hz hr hr'
    (coordinate_bound hn hi) k D (mass_nonneg f β (site N i)) (gaussian_pos N (β*a) i).le).trans
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum]
  have h₁ := mul_le_mul_of_nonneg_left (linear_cost f hn ht k) (by norm_num : (0:ℝ) ≤ 2)
  have h₂ := mul_le_mul_of_nonneg_left (exponential_cost hf he) (by positivity : 0 ≤ 1/(N:ℝ))
  rw [mul_one] at h₂
  exact add_le_add (add_le_add h₁ le_rfl) h₂

theorem testCost_mono (hn : 0 < N) (ht : 0 < D') {d e : ℝ} (h : d ≤ e)
    (k : ℕ) (D z r : ℝ) : testCost N k D' d D z r ≤ testCost N k D' e D z r := by
  unfold testCost
  have hp := momentBound_nonneg hn ht k
  gcongr


end Squeezing.GraphEnergy.Gaussian.Balance
