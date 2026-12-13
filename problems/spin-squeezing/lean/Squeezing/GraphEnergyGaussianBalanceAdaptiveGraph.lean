module

public import Squeezing.GraphEnergyGaussianBalanceAdaptiveDistance

@[expose] public section

/-!
# Decoupling of charge and adaptive spin-invariant measurements

After reading charge, the observer can choose an arbitrary finite
resolution in its spin commutant. The comparison law permits precisely
the same choice on a fresh Gibbs sample.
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
variable {X Y T : Op N}
variable {ι : Type} [Fintype ι] {f : w.Frame}

variable {P : Mat N} {J Jz c : ℝ}


def adaptiveConstant (J Jz β c m : ℝ) :=
  adaptiveCost (β*(J-Jz)) m (graphPrice J Jz β c 1) (scaleCost J Jz β c)
    (multiplier (β*J/2) (width (β*J/2) c))

theorem adaptive_graph_distance (s : ℕ → Resolution (system J Jz P) ι)
    (f : (system J Jz P).Frame)
    (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) (hm : Phase (β*J/2) m) (h₀ : 0 < m) :
    adaptiveDistance s f β (J-Jz) ≤ adaptiveConstant J Jz β c m * (rate P ^ 2 / N) := by
  have ht := mul_pos hβ (sub_pos.mpr hj)
  have hA : ‖(system J Jz P).A‖ ≤ 1 := by
    change ‖Spin.plane N 1‖ ≤ 1
    simpa only [inv_one] using Spin.norm_plane hn zero_lt_one
  have hd : ‖star (system J Jz P).A * (system J Jz P).A -
      (system J Jz P).A * star (system J Jz P).A‖ ≤ 1/(N:ℝ) := by
    have hh := Spin.small hn zero_lt_one
    rw [inv_one,one_pow] at hh
    exact hh
  exact adaptive_distance s (spin_lattice f rfl) hn hβ (sub_pos.mpr hj) h₀
    (hm.bounds.2.le.trans (by norm_num)) hA hd (rate_bounds hn P).2 (rate_one hn P)
    (zero_le_one.trans (criteria f h hg hn hc hβ hz hj hm).constant)
    (axial_moment f h hg hn hc hβ hz hj hm (half_pos ht).le le_rfl)
    (graph_variance f h hg hn hc hβ hz hj hm)
    (graph_transport h hg hn hc hβ hz hj hm zero_lt_one)

theorem adaptive_graph_hellinger (s : ℕ → Resolution (system J Jz P) ι)
    (f : (system J Jz P).Frame)
    (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) (hm : Phase (β*J/2) m) (h₀ : 0 < m) :
    (∑ i ∈ range (N+1), (1+coordinate N i^2) * ∑ l,
      (Real.sqrt ((s i).law f β l i) -
        Real.sqrt ((s i).weight β l * gaussian N (β*(J-Jz)) i ^ 2))^2) ≤
      adaptiveConstant J Jz β c m * (rate P ^ 2 / N) := by
  have hf := spin_lattice f rfl
  have h₁ (i : ℕ) (l : ι) : 0 ≤ (s i).root f β l i := hs_nonneg
  have h₂ (i : ℕ) (l : ι) :
      0 ≤ (s i).marginal f β l * gaussian N (β*(J-Jz)) i :=
    mul_nonneg (Real.sqrt_nonneg _) (gaussian_pos _ _ _).le
  simp only [Resolution.law_eq,Resolution.weight_eq _ hf,←mul_pow,Real.sqrt_sq (h₁ _ _),
    Real.sqrt_sq (h₂ _ _)]
  exact adaptive_graph_distance s f h hg hn hc hβ hz hj hm h₀


end Squeezing.GraphEnergy.Gaussian.Balance
