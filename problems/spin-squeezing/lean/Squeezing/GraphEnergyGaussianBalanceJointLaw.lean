module

public import Squeezing.GraphEnergyGaussianBalanceJointGraph

@[expose] public section

/-!
# Physical joint probabilities and the charge marginal

The square-root variables used for comparison are the nonnegative
square roots of the simultaneous probabilities. Tracing out the
extra outcome gives precisely the charge law.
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

def law (f : w.Frame) (β : ℝ) (l : ι) (i : ℕ) :=
  gibbs w.H (s.op l*s.op l * slice f (site N i)) β

def weight (β : ℝ) (l : ι) := gibbs w.H (s.op l*s.op l) β

theorem law_eq (f : w.Frame) (β : ℝ) (l : ι) (i : ℕ) :
    s.law f β l i = s.root f β l i ^2 := (s.measured f β l _).symm

theorem weight_eq (hf : Lattice f) (β : ℝ) (l : ι) :
    s.weight β l = s.marginal f β l ^2 := (s.marginal_measured hf β l).symm

theorem sum_law (hf : Lattice f) (β : ℝ) (l : ι) :
    ∑ i ∈ range (N+1), s.law f β l i = s.weight β l := by
  simp only [s.law_eq,s.weight_eq hf,marginal,length_sq]

theorem sum_weight (hf : Lattice f) (β : ℝ) :
    ∑ l, s.weight β l = 1 := by simp only [s.weight_eq hf,s.marginal_unit hf]

theorem sum_charge (f : w.Frame) (β : ℝ) (i : ℕ) :
    ∑ l, s.law f β l i = mass f β (site N i) := by
  simp only [s.law_eq,root,block,mul_assoc,s.left]
  rw [hs_basis f.B,mass]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_apply_eq_comp,slice_level]
  split
  · rw [root_diagonal,norm_smul,Complex.norm_real,Real.norm_eq_abs,f.B.norm_eq_one,
      mul_one,sq_abs,Real.sq_sqrt (f.prob_pos β j).le]
  simp

theorem hellinger_eq (hf : Lattice f) (β a : ℝ) :
    (∑ l, ∑ i ∈ range (N+1),
      (Real.sqrt (s.law f β l i) -
        Real.sqrt (s.weight β l * gaussian N (β*a) i ^2))^2) = s.distance f β a := by
  have h₀ (l : ι) (i : ℕ) : 0 ≤ s.root f β l i := hs_nonneg
  have h₁ (l : ι) (i : ℕ) : 0 ≤ s.marginal f β l * gaussian N (β*a) i :=
    mul_nonneg (Real.sqrt_nonneg _) (gaussian_pos _ _ _).le
  simp only [s.law_eq,s.weight_eq hf,←mul_pow,Real.sqrt_sq (h₀ _ _),Real.sqrt_sq (h₁ _ _),
    distance]

end Resolution

variable {P : Mat N} {J Jz c : ℝ}

theorem joint_graph_hellinger (s : Resolution (system J Jz P) ι)
    (f : (system J Jz P).Frame)
    (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) (hm : Phase (β*J/2) m) (h₀ : 0 < m) :
    (∑ l, ∑ i ∈ range (N+1),
      (Real.sqrt (s.law f β l i) -
        Real.sqrt (s.weight β l * gaussian N (β*(J-Jz)) i ^2))^2) ≤
      graphConstant J Jz β c m * (rate P ^ 2 / N) := by
  rw [s.hellinger_eq (spin_lattice f rfl)]
  exact joint_graph_distance s f h hg hn hc hβ hz hj hm h₀


end Squeezing.GraphEnergy.Gaussian.Balance
