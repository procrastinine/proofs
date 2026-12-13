module

public import Squeezing.GraphEnergyGaussianBalanceJointWeighted

@[expose] public section

/-!
# Conditional charge moments

The error after conditioning is averaged against the observed marginal.
This gives control for arbitrary bins of nonvanishing probability and
does not impose a lower bound on individual outcome probabilities.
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

def conditional (f : w.Frame) (β : ℝ) (k : ℕ) (l : ι) :=
  (∑ i ∈ range (N+1), s.law f β l i * coordinate N i^k)/s.weight β l

def loss (f : w.Frame) (β : ℝ) (k : ℕ) (z : ℝ) :=
  ∑ l, s.weight β l * |s.conditional f β k l-z|

theorem weight_nonneg (hf : Lattice f) (β : ℝ) (l : ι) :
    0 ≤ s.weight β l := by rw [s.weight_eq hf]; exact sq_nonneg _

theorem loss_nonneg (hf : Lattice f) (β : ℝ) (k : ℕ) (z : ℝ) :
    0 ≤ s.loss f β k z :=
  sum_nonneg fun _ _ => mul_nonneg (s.weight_nonneg hf _ _) (abs_nonneg _)

theorem loss_shift (hf : Lattice f) (β : ℝ) (k : ℕ) (z y : ℝ) :
    s.loss f β k z ≤ s.loss f β k y + |y-z| := by
  apply (sum_le_sum (s:=univ) fun l _ =>
    mul_le_mul_of_nonneg_left (abs_sub_le (s.conditional f β k l) y z)
      (s.weight_nonneg hf β l)).trans_eq
  simp only [mul_add,sum_add_distrib,←sum_mul,s.sum_weight hf,one_mul,loss]

theorem loss_bound (hf : Lattice f) (β a : ℝ) (k : ℕ) :
    s.loss f β k (gaussianAverage N (β*a) k) ≤ s.weighted f β a k := by
  refine sum_le_sum fun l _ => ?_
  by_cases h : s.weight β l = 0
  · rw [h,zero_mul]
    exact sum_nonneg fun _ _ => by positivity
  rw [←abs_of_nonneg (s.weight_nonneg hf β l),←abs_mul,mul_sub,conditional,
    mul_div_cancel₀ _ h,gaussianAverage,mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans_eq
  simp only [←mul_assoc,←sub_mul,abs_mul,abs_pow,abs_of_nonneg (s.weight_nonneg hf β l)]

theorem weighted_nonneg (f : w.Frame) (β a : ℝ) (k : ℕ) :
    0 ≤ s.weighted f β a k :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity

end Resolution

variable {P : Mat N} {J Jz c : ℝ}

theorem joint_graph_conditional (s : Resolution (system J Jz P) ι)
    (f : (system J Jz P).Frame)
    (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) (hm : Phase (β*J/2) m) (h₀ : 0 < m) (k : ℕ) :
    s.loss f β k (TiltedSpin.gaussian (1/(β*(J-Jz))) k) ≤ priceMoment P J Jz β c m k := by
  have hf := spin_lattice f rfl
  apply (s.loss_shift hf β k _ (gaussianAverage N (β*(J-Jz)) k)).trans
  exact add_le_add ((s.loss_bound hf β _ _).trans
    (joint_graph_weighted s f h hg hn hc hβ hz hj hm h₀ k))
      (continuum hn (mul_pos hβ (sub_pos.mpr hj)) k)


end Squeezing.GraphEnergy.Gaussian.Balance
