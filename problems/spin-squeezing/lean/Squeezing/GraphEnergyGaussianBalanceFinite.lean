module

public import Squeezing.GraphEnergyGaussianBalanceRate
public import Squeezing.GraphEnergyGaussianBalanceGraph

@[expose] public section

/-!
# The finite-volume charge law of a nonuniform easy-plane graph

For the physical Gibbs distribution of total z spin, the sum of squared
differences of square roots from a normalized discrete Gaussian is bounded
by a volume-independent coefficient times the square of the graph error
scale divided by the volume. The proof allows any joint energy-charge frame.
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


def graphConstant (J Jz β c m : ℝ) :=
  comparisonCost (β*(J-Jz)) m (graphPrice J Jz β c 1) (scaleCost J Jz β c)

theorem graph_distance (f : (system J Jz P).Frame)
    (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) (hm : Phase (β*J/2) m) (h₀ : 0 < m) :
    distance f β (J-Jz) ≤ graphConstant J Jz β c m * (rate P ^ 2 / N) := by
  have hd : ‖star (system J Jz P).A * (system J Jz P).A -
      (system J Jz P).A * star (system J Jz P).A‖ ≤ 1/(N:ℝ) := by
    have hh := Spin.small hn zero_lt_one
    rw [inv_one,one_pow] at hh
    exact hh
  have hV : variance f β m ≤ scaleCost J Jz β c * (rate P ^ 2 / N) := by
    have hM := (criteria f h hg hn hc hβ hz hj hm).mass
    rw [mul_pow,step_sq,inv_mul_eq_div] at hM
    exact (variance_le f β m).trans hM
  exact rate_distance (spin_lattice f rfl) hn hβ (sub_pos.mpr hj) h₀ (rate_one hn P)
    hd hV (graph_transport h hg hn hc hβ hz hj hm zero_lt_one)

theorem graph_hellinger (f : (system J Jz P).Frame)
    (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) (hm : Phase (β*J/2) m) (h₀ : 0 < m) :
    let p := fun i => mass f β (site N i)
    let g := fun i => gaussian N (β*(J-Jz)) i ^ 2
    (∑ i ∈ range (N+1), p i) = 1 ∧ (∑ i ∈ range (N+1), g i) = 1 ∧
      (∑ i ∈ range (N+1), (Real.sqrt (p i)-Real.sqrt (g i))^2) ≤
        graphConstant J Jz β c m * (rate P ^ 2 / N) := by
  refine ⟨total_mass (spin_lattice f rfl) β,gaussian_unit _ _,?_⟩
  simp only [Real.sqrt_sq (gaussian_pos _ _ _).le]
  exact graph_distance f h hg hn hc hβ hz hj hm h₀


end Squeezing.GraphEnergy.Gaussian.Balance
