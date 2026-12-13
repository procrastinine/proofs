module

public import Squeezing.GraphEnergyGaussianBalanceCentered

@[expose] public section

/-!
# Choosing a measurement after observing charge

The largest norm among a finite family of outcome vectors has the same
pointwise bound on its tilted difference as the vectors themselves.
Thus an energy bound on each edge, uniform over the measurements, incurs
no cost for the number of possible choices.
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


def size (x : ι → ℕ → ℝ) (i : ℕ) := Real.sqrt (∑ l, x l i ^2)

theorem size_nonneg (x : ι → ℕ → ℝ) (i : ℕ) : 0 ≤ size x i := Real.sqrt_nonneg _

theorem size_square (x : ι → ℕ → ℝ) (i : ℕ) : size x i ^ 2 = ∑ l, x l i ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem size_gradient (x : ι → ℕ → ℝ) (i : ℕ) :
    gradient N β a (size x) i ^ 2 ≤ ∑ l, gradient N β a (x l) i ^ 2 := by
  have hh : ∑ l, x l i * x l (i+1) ≤ size x i * size x (i+1) := by
    apply le_of_sq_le_sq _ (mul_nonneg (size_nonneg _ _) (size_nonneg _ _))
    rw [mul_pow,size_square,size_square]
    exact sum_mul_sq_le_sq_mul_sq univ _ _
  let t := slope N β a (site N i)
  have ht : 0 ≤ t := (Real.exp_pos _).le
  have he (l : ι) : 2*x l i*(t*x l (i+1)) = 2*t*(x l i*x l (i+1)) := by ring
  change (size x i-t*size x (i+1))^2 ≤ ∑ l, (x l i-t*x l (i+1))^2
  simp only [sub_sq,he,mul_pow,sum_add_distrib,sum_sub_distrib,←mul_sum,size_square]
  linarith only [mul_le_mul_of_nonneg_left hh ht]

theorem max_gradient {b : ℕ → ℕ} {x : ℕ → ℕ → ℝ} {i : ℕ}
    (h : ∀ j k, x (b k) j ≤ x (b j) j) {C : ℝ}
    (hg : ∀ j, gradient N β a (x (b j)) i ^ 2 ≤ C) :
    gradient N β a (fun j => x (b j) j) i ^ 2 ≤ C := by
  let t := slope N β a (site N i)
  have ht : 0 ≤ t := (Real.exp_pos _).le
  change (x (b i) i-t*x (b (i+1)) (i+1))^2 ≤ C
  rcases le_total (t*x (b (i+1)) (i+1)) (x (b i) i) with hi|hi
  · apply le_trans _ (hg i)
    apply pow_le_pow_left₀ (sub_nonneg.mpr hi)
    exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (h (i+1) i) ht)
  apply le_trans _ (hg (i+1))
  rw [sub_sq_comm,gradient,sub_sq_comm (x _ _)]
  exact pow_le_pow_left₀ (sub_nonneg.mpr hi) (sub_le_sub le_rfl (h i (i+1))) 2


end Squeezing.GraphEnergy.Gaussian.Balance
