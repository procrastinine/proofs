module

public import Squeezing.GraphEnergyGaussianBalanceJointGradient
public import Squeezing.GraphEnergyGaussianBalanceRate

@[expose] public section

/-!
# Gaussian product law for compatible measurements

The comparison uses the actual marginal for the supplementary
measurement. Outcomes of arbitrarily small probability are permitted,
since normalization is homogeneous in each block.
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


namespace Resolution

variable (s : Resolution w ι)

def marginal (f : w.Frame) (β : ℝ) (l : ι) := length N (s.root f β l)

def distance (f : w.Frame) (β a : ℝ) :=
  ∑ l, ∑ i ∈ range (N+1),
    (s.root f β l i - s.marginal f β l * gaussian N (β*a) i)^2

theorem marginal_measured (hf : Lattice f) (β : ℝ) (l : ι) :
    s.marginal f β l ^2 = gibbs w.H (s.op l*s.op l) β := by
  simp only [marginal,length_sq,root,block,slice_total hf]
  rw [hs_sq,star_mul,s.self,root_star w.hH,←base_mean w.hH,base,mean,
    ←mul_assoc, mul_assoc (gibbsRoot w.H β) (s.op l),
    cyclic (gibbsRoot w.H β * _),←mul_assoc]

theorem marginal_unit (hf : Lattice f) (β : ℝ) :
    ∑ l, s.marginal f β l ^2 = 1 := by
  simp only [marginal,length_sq,s.root_sum hf]

theorem compare_one (f : w.Frame) (hn : 0 < N) (ht : 0 < β*a) (hm : 0 < m) (l : ι) :
    ∑ i ∈ range (N+1),
      (s.root f β l i - s.marginal f β l * gaussian N (β*a) i)^2 ≤
      4/m^2 * ((∑ i ∈ range (N+1), (m*s.root f β l i - s.raised f β l i)^2) +
        2 * (pathCost N (β*a) * ∑ i ∈ range N, gradient N β a (s.raised f β l) i ^ 2)) := by
  let c := length N (s.raised f β l)
  apply (normalize_bound (N:=N) (s.root f β l) (fun _ => hs_nonneg) (β*a) (c/m)).trans
  have he (x y z : ℝ) : (x-c/m*z)^2 ≤ 2/m^2 * ((m*x-y)^2+(y-c*z)^2) := by
    field_simp
    nlinarith only [sq_nonneg ((m*x-y)-(y-c*z))]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (s:=range (N+1)) fun i _ =>
    he (s.root f β l i) (s.raised f β l i) (gaussian N (β*a) i))
      (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [←mul_sum,sum_add_distrib,←mul_assoc,show 2*(2/m^2) = 4/m^2 by ring]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (gaussian_comparison hn ht (s.raised f β l) (fun _ => intensity_nonneg _ _)))
      (by positivity)

theorem comparison (hf : Lattice f) (hn : 0 < N) (hβ : 0 < β) (ha : 0 < a)
    (hm : 0 < m) (hd : ‖star w.A*w.A-w.A*star w.A‖ ≤ D) :
    s.distance f β a ≤ 4/m^2 * (thermal w.H (radial w.A m) β ^ 2/m^2 +
      4*pathCost N (β*a)*jointEnergy w β a m D) := by
  have ht := mul_pos hβ ha
  have hp : 0 ≤ pathCost N (β*a) := by unfold pathCost; positivity
  apply (sum_le_sum (s:=univ) fun l _ => s.compare_one f hn ht hm l).trans
  rw [←mul_sum,sum_add_distrib,←mul_sum,←mul_sum]
  refine mul_le_mul_of_nonneg_left (add_le_add (s.radial_sum hf β hm) ?_) (by positivity)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (s.gradient_sum hf hβ ha hm hd) hp) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  ring

theorem rate_distance {r K G : ℝ} (hf : Lattice f) (hn : 0 < N)
    (hβ : 0 < β) (ha : 0 < a) (hm : 0 < m) (hr : 1 ≤ r)
    (hd : ‖star w.A*w.A-w.A*star w.A‖ ≤ 1/(N:ℝ))
    (hv : thermal w.H (radial w.A m) β ^ 2 ≤ K * (r^2/N))
    (hh : hs (error w β a) ≤ G*r/N) :
    s.distance f β a ≤ comparisonCost (β*a) m G K * (r^2/N) :=
  (s.comparison hf hn hβ ha hm hd).trans
    (rate_distance_of_bound hn (mul_pos hβ ha) hv (rate_energy_of_bound hr hv hh))

end Resolution


end Squeezing.GraphEnergy.Gaussian.Balance
