module

public import Squeezing.GraphEnergyGaussianBalanceWeighted

@[expose] public section

/-!
# Finite graph moments at arbitrary degree

The charge exponential moment supplies the cutoff for the genuine Gibbs
law. Combining it with the square-root estimate bounds all weighted total
variations and therefore all moments of the normalized spin.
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


open Layer.Thermal

def gaussianAverage (N : ℕ) (θ : ℝ) (k : ℕ) :=
  ∑ i ∈ range (N+1), probability N θ i * coordinate N i^k

def weightedCost (P : Mat N) (J Jz β c m : ℝ) (k : ℕ) :=
  testCost N k (β*(J-Jz)) (graphConstant J Jz β c m * (rate P^2/N))
    (multiplier (β*J/2) (width (β*J/2) c)) (β*(J-Jz)/2) (rate P)

theorem test_moment {f : w.Frame} (hf : Lattice f) (β a : ℝ) (k : ℕ) :
    |moment f β k - gaussianAverage N (β*a) k| ≤ weighted f β a k := by
  have he := sector_sum hf β (fun x => (step N*x)^k)
  change (∑ i ∈ range (N+1), mass f β (site N i)*coordinate N i^k) = moment f β k at he
  rw [←he,gaussianAverage,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans_eq
  simp only [←sub_mul,abs_mul,abs_pow,weighted]

theorem graph_weighted (f : (system J Jz P).Frame)
    (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) (hm : Phase (β*J/2) m) (h₀ : 0 < m) (k : ℕ) :
    weighted f β (J-Jz) k ≤ weightedCost P J Jz β c m k := by
  have ht := mul_pos hβ (sub_pos.mpr hj)
  have he := axial_moment f h hg hn hc hβ hz hj hm (half_pos ht).le le_rfl
  exact (weighted_bound (spin_lattice f rfl) hn ht (half_pos ht) (rate_bounds hn P).2
    (zero_le_one.trans (rate_one hn P)) he k).trans
      (testCost_mono hn ht (graph_distance f h hg hn hc hβ hz hj hm h₀) _ _ _ _)

theorem graph_moments (f : (system J Jz P).Frame)
    (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) (hm : Phase (β*J/2) m) (h₀ : 0 < m) (k : ℕ) :
    |moment f β k - gaussianAverage N (β*(J-Jz)) k| ≤ weightedCost P J Jz β c m k :=
  (test_moment (spin_lattice f rfl) _ _ _).trans (graph_weighted f h hg hn hc hβ hz hj hm h₀ k)


end Squeezing.GraphEnergy.Gaussian.Balance
