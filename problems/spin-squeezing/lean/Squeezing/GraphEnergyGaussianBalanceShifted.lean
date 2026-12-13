module

public import Squeezing.GraphEnergyGaussianBalanceShiftWeight
public import Squeezing.GraphEnergyGaussianBalanceConditional

@[expose] public section

/-!
# Conditional moments with the improved degree dependence

The linear term still sees the full polynomial degree through
the Gaussian moment. Only the excess degree beyond two affects
the power of the graph rate in the quadratic error.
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


def shiftedCost (N k : ℕ) (θ d v D z r : ℝ) :=
  2*Real.sqrt (momentBound θ (k+2)*d) + Real.sqrt (cutoff k D (z/2)*r)^k*v + 2/z/N

theorem shifted_mono (hn : 0 < N) (ht : 0 < β*a) {d e v u : ℝ} (h : d ≤ e) (h' : v ≤ u)
    (k : ℕ) (D z r : ℝ) :
    shiftedCost N k (β*a) d v D z r ≤ shiftedCost N k (β*a) e u D z r := by
  unfold shiftedCost
  have hp := momentBound_nonneg hn ht (k+2)
  gcongr

namespace Resolution

variable (s : Resolution w ι)

variable {r z : ℝ}

theorem shifted_bound (hf : Lattice f) (hn : 0 < N)
    (ht : 0 < β*a) (hz : 0 < z) (hr : Real.log N ≤ r) (hr' : 0 ≤ r)
    (he : ∑ i, f.prob β i * Real.exp (z * Gaussian.charge f i ^ 2) ≤ Real.exp (D*r)) (k : ℕ) :
    s.weighted f β a (k+2) ≤
      shiftedCost N k (β*a) (s.distance f β a) (s.secondDistance f β a) D z r := by
  have hh := sum_le_sum (s:=univ) fun l _ => sum_le_sum (s:=range (N+1)) fun i hi =>
    shifted_one hn hz hr hr' (coordinate_bound hn hi) k D
      (show 0 ≤ s.law f β l i by rw [s.law_eq]; exact sq_nonneg _)
      (mul_nonneg (show 0 ≤ s.marginal f β l from Real.sqrt_nonneg _) (gaussian_pos N (β*a) i).le)
  have hs (l : ι) (i : ℕ) : Real.sqrt (s.law f β l i) = s.root f β l i :=
    by rw [s.law_eq,Real.sqrt_sq (show 0 ≤ s.root f β l i from hs_nonneg)]
  have hu (l : ι) (i : ℕ) : (s.marginal f β l * gaussian N (β*a) i)^2 =
      s.weight β l*probability N (β*a) i := by rw [s.weight_eq hf,probability,mul_pow]
  simp only [hs,hu,sum_add_distrib,←mul_sum] at hh
  apply hh.trans
  have h₁ := mul_le_mul_of_nonneg_left (s.linear_cost hf hn ht (k+2)) (by norm_num : (0:ℝ) ≤ 2)
  have h₂ := mul_le_mul_of_nonneg_left (s.exponential_cost hf he) (by positivity : 0 ≤ 2/z/(N:ℝ))
  rw [mul_one] at h₂
  exact add_le_add (add_le_add h₁ le_rfl) h₂
end Resolution

variable {P : Mat N} {J Jz c : ℝ}

def shiftedGraphCost (P : Mat N) (J Jz β c m : ℝ) (k : ℕ) :=
  shiftedCost N k (β*(J-Jz)) (graphConstant J Jz β c m * (rate P^2/N))
    (secondConstant J Jz β c m * (rate P^2/N))
    (multiplier (β*J/2) (width (β*J/2) c)) (β*(J-Jz)/2) (rate P)

theorem joint_graph_shifted (s : Resolution (system J Jz P) ι)
    (f : (system J Jz P).Frame)
    (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) (hm : Phase (β*J/2) m) (h₀ : 0 < m) (k : ℕ) :
    s.weighted f β (J-Jz) (k+2) ≤ shiftedGraphCost P J Jz β c m k := by
  have ht := mul_pos hβ (sub_pos.mpr hj)
  have he := axial_moment f h hg hn hc hβ hz hj hm (half_pos ht).le le_rfl
  exact (s.shifted_bound (spin_lattice f rfl) hn ht (half_pos ht) (rate_bounds hn P).2
    (zero_le_one.trans (rate_one hn P)) he k).trans
      (shifted_mono hn ht (joint_graph_distance s f h hg hn hc hβ hz hj hm h₀)
        (joint_graph_second s f h hg hn hc hβ hz hj hm h₀) _ _ _ _)

theorem joint_graph_shifted_conditional (s : Resolution (system J Jz P) ι)
    (f : (system J Jz P).Frame)
    (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) (hm : Phase (β*J/2) m) (h₀ : 0 < m) (k : ℕ) :
    s.loss f β (k+2) (TiltedSpin.gaussian (1/(β*(J-Jz))) (k+2)) ≤
      shiftedGraphCost P J Jz β c m k + continuumCost (β*(J-Jz)) (k+2)*step N := by
  have hf := spin_lattice f rfl
  apply (s.loss_shift hf β _ _ (gaussianAverage N (β*(J-Jz)) (k+2))).trans
  exact add_le_add ((s.loss_bound hf β _ _).trans
    (joint_graph_shifted s f h hg hn hc hβ hz hj hm h₀ k))
      (continuum hn (mul_pos hβ (sub_pos.mpr hj)) _)


end Squeezing.GraphEnergy.Gaussian.Balance
