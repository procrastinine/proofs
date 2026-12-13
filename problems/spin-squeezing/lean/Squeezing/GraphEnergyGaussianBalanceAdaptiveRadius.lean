module

public import Squeezing.GraphEnergyGaussianBalanceAdaptiveSlice

@[expose] public section

/-!
# Weighted radial error for charge-dependent measurements

A cutoff at squared charge of order the graph rate is enough because
the unweighted radial estimate gains one factor of that rate. At large
charges we use only the common charge marginal.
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


variable {z r K : ℝ}

def adaptiveRadialCost (m K D z : ℝ) := K/m^2 + (cutoff 2 D z*K/m^2 + 1)

theorem adaptive_misfit (s : ℕ → Resolution w ι)
    (hf : Lattice f) (hn : 0 < N) (hm : 0 < m) (hu : m ≤ 1)
    (hA : ‖w.A‖ ≤ 1) (hz : 0 < z) (hr : Real.log N ≤ r) (hr' : 1 ≤ r)
    (he : ∑ i, f.prob β i * Real.exp (z * Gaussian.charge f i ^ 2) ≤ Real.exp (D*r))
    (hv : thermal w.H (radial w.A m) β ^ 2 ≤ K * (r/N)) (hk : 0 ≤ K) :
    ∑ i ∈ range (N+1), (1+coordinate N i^2)*∑ l, (s i).misfit f β m l i ^ 2 ≤
      adaptiveRadialCost m K D z * (r^2/N) := by
  have hr₀ := zero_le_one.trans hr'
  have hd : ∑ i ∈ range (N+1), ∑ l, (s i).misfit f β m l i ^ 2 ≤
      K * (r/N) / m^2 := by
    apply (sum_le_sum (s:=range (N+1)) fun i _ => (s i).misfit_site f β hm i).trans
    rw [←sum_div,levelVariance_sum hf]
    exact div_le_div_of_nonneg_right hv (sq_nonneg _)
  have h₁ : ∑ i ∈ range (N+1), ∑ l, (s i).misfit f β m l i ^ 2 ≤ K/m^2 * (r^2/N) := by
    apply hd.trans
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by nlinarith only [hr'] : r ≤ r^2)
        (Nat.cast_nonneg _)) hk) (sq_nonneg _)
  have ht (i) (hi : i ∈ range (N+1)) :
      coordinate N i ^ 2 * ∑ l, (s i).misfit f β m l i ^ 2 ≤
        cutoff 2 D z*r * (∑ l, (s i).misfit f β m l i ^ 2) +
          (1/(N:ℝ)) * (mass f β (site N i)*Real.exp (z*coordinate N i^2-D*r)) := by
    have hh := sum_le_sum (s:=univ) fun l _ =>
      (s i).misfit_one f hn β D hm.le hu hA hz hr hr₀ l hi
    simp only [sum_add_distrib,←mul_sum,←sum_mul,Resolution.sum_charge] at hh
    exact hh
  simp only [add_mul (1:ℝ),one_mul,sum_add_distrib]
  rw [adaptiveRadialCost,add_mul]
  refine add_le_add h₁ ?_
  apply (sum_le_sum ht).trans
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  have hh := mul_le_mul_of_nonneg_left (exponential_cost hf he) (by positivity : 0 ≤ 1/(N:ℝ))
  rw [mul_one] at hh
  apply (add_le_add (mul_le_mul_of_nonneg_left hd (by unfold cutoff; positivity :
    0 ≤ cutoff 2 D z*r)) (hh.trans (div_le_div_of_nonneg_right (one_le_pow₀ hr' (n:=2))
      (Nat.cast_nonneg N)))).trans_eq
  ring


end Squeezing.GraphEnergy.Gaussian.Balance
