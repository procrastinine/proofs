module

public import Squeezing.GraphEnergyGaussianBalanceMisfit

@[expose] public section

/-!
# A charge-weighted Hellinger estimate

For any secondary measurement preserving the spin algebra, weighting
the squared Hellinger error by the squared charge fluctuation costs
only a new constant. The rate in the volume stays the same.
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


def secondCost (θ m G K D : ℝ) :=
  2/m^2 * ((cutoff 2 D (θ/2)*K/m^2 + 1) +
    centerCost θ m (comparisonCost θ m G K) K (energyCost θ m G K))

namespace Resolution

variable (s : Resolution w ι)

def secondDistance (f : w.Frame) (β a : ℝ) :=
  ∑ l, ∑ i ∈ range (N+1), coordinate N i ^2 * s.offset f β a l i ^2

theorem second_one (f : w.Frame) (β a : ℝ) (hm : 0 < m) (l : ι) (i : ℕ) :
    coordinate N i ^2 * s.offset f β a l i ^2 ≤ 2/m^2 *
      (coordinate N i ^2 * s.misfit f β m l i ^ 2 +
        coordinate N i ^2 * s.centered f β a m l i ^ 2) := by
  have he : m*s.offset f β a l i = s.misfit f β m l i + s.centered f β a m l i := by
    unfold offset misfit centered
    ring
  have hh (x y : ℝ) : (x+y)^2 ≤ 2*(x^2+y^2) := by linarith only [sq_nonneg (x-y)]
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hm),mul_assoc,mul_comm _ (m^2),
    ←mul_pow,he,←mul_add,mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (hh _ _) (sq_nonneg _)

theorem second_distance {K r G : ℝ} (hf : Lattice f) (hn : 0 < N)
    (hβ : 0 < β) (ha : 0 < a) (hm : 0 < m) (hu : m ≤ 1) (hA : ‖w.A‖ ≤ 1)
    (hd : ‖star w.A*w.A-w.A*star w.A‖ ≤ 1/(N:ℝ))
    (hr : Real.log N ≤ r) (hr' : 1 ≤ r) (hk : 0 ≤ K)
    (he : ∑ i, f.prob β i * Real.exp (β*a/2 * Gaussian.charge f i ^ 2) ≤ Real.exp (D*r))
    (hv : thermal w.H (radial w.A m) β ^ 2 ≤ K * (r/N))
    (hh : hs (error w β a) ≤ G*r/N) :
    s.secondDistance f β a ≤ secondCost (β*a) m G K D * (r^2/N) := by
  have ht := mul_pos hβ ha
  have hv' := hv.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (by nlinarith only [hr'] : r ≤ r^2) (Nat.cast_nonneg _)) hk)
  have hc := s.rate_distance hf hn hβ ha hm hr' hd hv' hh
  have hg := (s.gradient_sum hf hβ ha hm hd).trans (mul_le_mul_of_nonneg_left
    (rate_energy_of_bound hr' hv' hh) (by norm_num))
  have h₁ := s.misfit_sum hf hn hm hu hA (half_pos ht) hr hr' he hv
  have h₂ := s.centered_weight hf hn ht hm hv' hc hg
  apply (sum_le_sum (s:=univ) fun l _ => sum_le_sum (s:=range (N+1)) fun i _ =>
    s.second_one f β a hm l i).trans
  simp only [sum_add_distrib,←mul_sum]
  apply (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity : 0 ≤ 2/m^2)).trans_eq
  rw [secondCost,←add_mul,mul_assoc]

end Resolution

variable {P : Mat N} {J Jz c : ℝ}

def secondConstant (J Jz β c m : ℝ) :=
  secondCost (β*(J-Jz)) m (graphPrice J Jz β c 1) (scaleCost J Jz β c)
    (multiplier (β*J/2) (width (β*J/2) c))

theorem joint_graph_second (s : Resolution (system J Jz P) ι)
    (f : (system J Jz P).Frame)
    (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) (hm : Phase (β*J/2) m) (h₀ : 0 < m) :
    s.secondDistance f β (J-Jz) ≤ secondConstant J Jz β c m * (rate P ^ 2 / N) := by
  have ht := mul_pos hβ (sub_pos.mpr hj)
  have hA : ‖(system J Jz P).A‖ ≤ 1 := by
    change ‖Spin.plane N 1‖ ≤ 1
    simpa only [inv_one] using Spin.norm_plane hn zero_lt_one
  have hd : ‖star (system J Jz P).A * (system J Jz P).A -
      (system J Jz P).A * star (system J Jz P).A‖ ≤ 1/(N:ℝ) := by
    have hh := Spin.small hn zero_lt_one
    rw [inv_one,one_pow] at hh
    exact hh
  exact s.second_distance (spin_lattice f rfl) hn hβ (sub_pos.mpr hj) h₀
    (hm.bounds.2.le.trans (by norm_num)) hA hd (rate_bounds hn P).2 (rate_one hn P)
    (zero_le_one.trans (criteria f h hg hn hc hβ hz hj hm).constant)
    (axial_moment f h hg hn hc hβ hz hj hm (half_pos ht).le le_rfl)
    (graph_variance f h hg hn hc hβ hz hj hm)
    (graph_transport h hg hn hc hβ hz hj hm zero_lt_one)


end Squeezing.GraphEnergy.Gaussian.Balance
