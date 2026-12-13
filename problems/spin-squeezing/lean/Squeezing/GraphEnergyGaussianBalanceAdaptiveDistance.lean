module

public import Squeezing.GraphEnergyGaussianBalanceAdaptiveRadius
public import Squeezing.GraphEnergyGaussianBalanceAdaptiveCenter

@[expose] public section

/-!
# Weighted Hellinger distance after reading the charge

Compare each conditional measurement to the distribution of that same
measurement on the original Gibbs state. The comparison law first samples
an independent Gaussian charge and then performs the measurement indexed
by that charge.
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


def adaptiveCost (θ m G K D : ℝ) :=
  2/m^2 * (adaptiveRadialCost m K D (θ/2) +
    adaptiveCenterCost θ m (comparisonCost θ m G K) K (energyCost θ m G K))

def adaptiveDistance (s : ℕ → Resolution w ι) (f : w.Frame) (β a : ℝ) :=
  ∑ i ∈ range (N+1), (1+coordinate N i^2)*∑ l, (s i).offset f β a l i ^ 2

theorem Resolution.offset_square (s : Resolution w ι) (f : w.Frame) (β a : ℝ) (hm : 0 < m)
    (l : ι) (i : ℕ) :
    s.offset f β a l i ^2 ≤ 2/m^2 *
      (s.misfit f β m l i ^ 2 + s.centered f β a m l i ^ 2) := by
  have he : m*s.offset f β a l i = s.misfit f β m l i + s.centered f β a m l i := by
    unfold offset misfit centered
    ring
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hm),mul_comm _ (m^2),
    ←mul_pow,he]
  linarith only [sq_nonneg (s.misfit f β m l i-s.centered f β a m l i)]

theorem adaptive_distance {K r G : ℝ} (s : ℕ → Resolution w ι)
    (hf : Lattice f) (hn : 0 < N) (hβ : 0 < β) (ha : 0 < a) (hm : 0 < m)
    (hu : m ≤ 1) (hA : ‖w.A‖ ≤ 1)
    (hd : ‖star w.A*w.A-w.A*star w.A‖ ≤ 1/(N:ℝ))
    (hr : Real.log N ≤ r) (hr' : 1 ≤ r) (hk : 0 ≤ K)
    (he : ∑ i, f.prob β i * Real.exp (β*a/2 * Gaussian.charge f i ^ 2) ≤ Real.exp (D*r))
    (hv : thermal w.H (radial w.A m) β ^ 2 ≤ K * (r/N))
    (hh : hs (error w β a) ≤ G*r/N) :
    adaptiveDistance s f β a ≤ adaptiveCost (β*a) m G K D * (r^2/N) := by
  have ht := mul_pos hβ ha
  have hv' := hv.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (by nlinarith only [hr'] : r ≤ r^2) (Nat.cast_nonneg _)) hk)
  have hc (j : ℕ) := (s j).rate_distance hf hn hβ ha hm hr' hd hv' hh
  have h₁ := adaptive_misfit s hf hn hm hu hA (half_pos ht) hr hr' he hv hk
  have h₂ := adaptive_center s hf hn hβ ha hm hd hv' hc (rate_energy_of_bound hr' hv' hh)
  have ho (i : ℕ) : (1+coordinate N i^2) * (∑ l, (s i).offset f β a l i ^2) ≤
      2/m^2 * ((1+coordinate N i^2) * (∑ l, (s i).misfit f β m l i ^ 2) +
        (1+coordinate N i^2) * (∑ l, (s i).centered f β a m l i ^ 2)) := by
    rw [←mul_add,mul_left_comm (2/m^2),←sum_add_distrib,mul_sum _ _ (2/m^2)]
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum fun l _ => (s i).offset_square f β a hm l i) (by positivity)
  apply (sum_le_sum (s:=range (N+1)) fun i _ => ho i).trans
  rw [←mul_sum,sum_add_distrib]
  apply (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity : 0 ≤ 2/m^2)).trans_eq
  rw [adaptiveCost,←add_mul,mul_assoc]


end Squeezing.GraphEnergy.Gaussian.Balance
