module

public import Squeezing.GraphEnergyGaussianBalanceGraphNorm
public import Squeezing.GraphEnergyGaussianBalanceJoint

@[expose] public section

/-!
# The joint Gaussian approximation on easy-plane graphs

A simultaneous measurement of charge and any finite collection of effects
preserving the spin algebra has the same Hellinger estimate as the charge
alone. Its actual second marginal is retained in the product law.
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


theorem graph_norm_mean (f : (system J Jz P).Frame) (hn : 0 < N) (m β : ℝ) :
    thermal (system J Jz P).H (radial (system J Jz P).A m) β ^2 ≤ 3*step N^2 *
      (mean (base (xxz 0 J Jz P) β) ((Gaussian.radial N m)^2) + 2*moment f β 2) := by
  have hh := sum_le_sum (s:=univ) fun i _ =>
    mul_le_mul_of_nonneg_left (graph_norm_sq f hn i m) (f.prob_pos β i).le
  rw [base_mean (ferro_symm _ _ _),thermal_sq (system J Jz P).hH]
  change _ ≤ 3*step N^2 * (gibbs (system J Jz P).H ((Gaussian.radial N m)^2) β + _)
  rw [f.weighted,f.weighted,moment]
  simp only [Magnet.expval_sq]
  simpa only [mul_left_comm (f.prob β _) (3*step N^2),←mul_sum,mul_add,
    sum_add_distrib,mul_left_comm (f.prob β _) 2] using hh

theorem mass_cost_le (c : ℝ) (ha : 0 < β*(J-Jz)/2) :
    3*(|radialCost (β*J/2) (β*Jz/2) c|+4*tailCost J Jz β c) ≤ scaleCost J Jz β c := by
  let S := radialCost (β*J/2) (β*Jz/2) c
  let C := tailCost J Jz β c
  have hC : 0 ≤ C := by unfold C tailCost cost; exact div_nonneg (by positivity) ha.le
  have hu : 3*(|S|+4*C) ≤ massCost S C := by
    unfold massCost
    nlinarith only [hC,mul_nonneg hC (abs_nonneg S),sq_nonneg C]
  apply hu.trans
  unfold scaleCost
  exact (le_abs_self _).trans ((le_add_of_nonneg_left (by positivity)).trans
    (le_add_of_nonneg_right (abs_nonneg _)))

theorem graph_variance (f : (system J Jz P).Frame)
    (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) (hm : Phase (β*J/2) m) :
    thermal (system J Jz P).H (radial (system J Jz P).A m) β ^2 ≤
      scaleCost J Jz β c * (rate P/N) := by
  have hr := rate_one hn P
  have hr' : 0 ≤ rate P := zero_le_one.trans hr
  have hh := (gibbs_concentration h hg hn hc hβ hz hj hm).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) hr')
  have ha := half_pos (mul_pos hβ (sub_pos.mpr hj))
  have hu : moment f β 2 ≤ 2*tailCost J Jz β c * rate P :=
    second_moment f hn ha (axial_moment f h hg hn hc hβ hz hj hm ha.le le_rfl)
  apply (graph_norm_mean f hn m β).trans
  rw [step_sq]
  apply le_trans _ (mul_le_mul_of_nonneg_right (mass_cost_le c ha)
    (by positivity : 0 ≤ rate P/N))
  rw [div_eq_inv_mul (rate P) N]
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (N:ℝ)⁻¹),
    mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (N:ℝ)⁻¹)]

variable {ι : Type} [Fintype ι]

theorem joint_graph_distance (s : Resolution (system J Jz P) ι)
    (f : (system J Jz P).Frame)
    (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) (hm : Phase (β*J/2) m) (h₀ : 0 < m) :
    s.distance f β (J-Jz) ≤ graphConstant J Jz β c m * (rate P ^ 2 / N) := by
  have hd : ‖star (system J Jz P).A * (system J Jz P).A -
      (system J Jz P).A * star (system J Jz P).A‖ ≤ 1/(N:ℝ) := by
    have hh := Spin.small hn zero_lt_one
    rw [inv_one,one_pow] at hh
    exact hh
  have hv := graph_variance f h hg hn hc hβ hz hj hm
  have hk := (criteria f h hg hn hc hβ hz hj hm).constant
  have hr := rate_one hn P
  exact s.rate_distance (spin_lattice f rfl) hn hβ (sub_pos.mpr hj) h₀ hr hd
    (hv.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by nlinarith only [hr] : rate P ≤ rate P^2)
        (by positivity)) (zero_le_one.trans hk)))
    (graph_transport h hg hn hc hβ hz hj hm zero_lt_one)


end Squeezing.GraphEnergy.Gaussian.Balance
