module

public import Squeezing.GraphEnergyGaussianBalanceJointLaw

@[expose] public section

/-!
# Weighted convergence of joint probabilities

The projected charge tail is controlled by the unconditioned charge
tail. The Gaussian term depends on the second measurement only through
a marginal of total mass one.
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

variable {r z : ℝ}

def weighted (f : w.Frame) (β a : ℝ) (k : ℕ) :=
  ∑ l, ∑ i ∈ range (N+1),
    |s.law f β l i-s.weight β l*probability N (β*a) i| * |coordinate N i|^k

theorem distance_nonneg (f : w.Frame) (β a : ℝ) : 0 ≤ s.distance f β a :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem linear_cost (hf : Lattice f) (hn : 0 < N) (ht : 0 < β*a) (k : ℕ) :
    (∑ l, ∑ i ∈ range (N+1), s.marginal f β l * gaussian N (β*a) i * |coordinate N i|^k *
      |s.root f β l i-s.marginal f β l * gaussian N (β*a) i|) ≤
      Real.sqrt (momentBound (β*a) k*s.distance f β a) := by
  apply Real.le_sqrt_of_sq_le
  have hh := sum_mul_sq_le_sq_mul_sq (univ ×ˢ range (N+1))
    (fun x : ι × ℕ => s.marginal f β x.1 * gaussian N (β*a) x.2 * |coordinate N x.2|^k)
    (fun x => |s.root f β x.1 x.2-s.marginal f β x.1 * gaussian N (β*a) x.2|)
  simp only [sum_product] at hh
  apply hh.trans
  have h₀ (x : ℝ) : |x^2| = x^2 := abs_of_nonneg (sq_nonneg x)
  simp only [mul_pow,←abs_pow,h₀]
  refine mul_le_mul_of_nonneg_right ?_ (s.distance_nonneg f β a)
  simp only [mul_assoc,←mul_sum,←sum_mul,s.marginal_unit hf,one_mul]
  exact gaussian_moment hn ht k

theorem exponential_cost (hf : Lattice f)
    (he : ∑ i, f.prob β i * Real.exp (z * Gaussian.charge f i ^ 2) ≤ Real.exp (D*r)) :
    ∑ l, ∑ i ∈ range (N+1), s.law f β l i*Real.exp (z*coordinate N i^2-D*r) ≤ 1 := by
  rw [sum_comm]
  simp only [←sum_mul,s.sum_charge]
  exact Balance.exponential_cost hf he

theorem weighted_bound (hf : Lattice f) (hn : 0 < N)
    (ht : 0 < β*a) (hz : 0 < z) (hr : Real.log N ≤ r) (hr' : 0 ≤ r)
    (he : ∑ i, f.prob β i * Real.exp (z * Gaussian.charge f i ^ 2) ≤ Real.exp (D*r)) (k : ℕ) :
    s.weighted f β a k ≤ testCost N k (β*a) (s.distance f β a) D z r := by
  have hh := sum_le_sum (s:=univ) fun l _ => sum_le_sum (s:=range (N+1)) fun i hi =>
    weighted_one hn hz hr hr' (coordinate_bound hn hi) k D
      (show 0 ≤ s.law f β l i by rw [s.law_eq]; exact sq_nonneg _)
      (mul_nonneg (show 0 ≤ s.marginal f β l from Real.sqrt_nonneg _) (gaussian_pos N (β*a) i).le)
  have hs (l : ι) (i : ℕ) : Real.sqrt (s.law f β l i) = s.root f β l i :=
    by rw [s.law_eq,Real.sqrt_sq (show 0 ≤ s.root f β l i from hs_nonneg)]
  have hu (l : ι) (i : ℕ) : (s.marginal f β l * gaussian N (β*a) i)^2 =
      s.weight β l*probability N (β*a) i := by rw [s.weight_eq hf,probability,mul_pow]
  simp only [hs,hu,sum_add_distrib,←mul_sum] at hh
  apply hh.trans
  have h₁ := mul_le_mul_of_nonneg_left (s.linear_cost hf hn ht k) (by norm_num : (0:ℝ) ≤ 2)
  have h₂ := mul_le_mul_of_nonneg_left (s.exponential_cost hf he) (by positivity : 0 ≤ 1/(N:ℝ))
  rw [mul_one] at h₂
  exact add_le_add (add_le_add h₁ le_rfl) h₂

end Resolution

variable {P : Mat N} {J Jz c : ℝ}

theorem joint_graph_weighted (s : Resolution (system J Jz P) ι)
    (f : (system J Jz P).Frame)
    (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) (hm : Phase (β*J/2) m) (h₀ : 0 < m) (k : ℕ) :
    s.weighted f β (J-Jz) k ≤ weightedCost P J Jz β c m k := by
  have ht := mul_pos hβ (sub_pos.mpr hj)
  have he := axial_moment f h hg hn hc hβ hz hj hm (half_pos ht).le le_rfl
  exact (s.weighted_bound (spin_lattice f rfl) hn ht (half_pos ht) (rate_bounds hn P).2
    (zero_le_one.trans (rate_one hn P)) he k).trans
      (testCost_mono hn ht (joint_graph_distance s f h hg hn hc hβ hz hj hm h₀) _ _ _ _)


end Squeezing.GraphEnergy.Gaussian.Balance
