module

public import Squeezing.GraphEnergyGaussianBalanceNormalize
public import Squeezing.GraphEnergyGaussianBalanceDiagonal
public import Squeezing.GraphEnergyGaussianBalanceTransport

@[expose] public section

/-!
# Removing the distinction between raising and lowering

The measured commutator and the diagonal radial variance bound the
difference between the two sector intensities in square-root distance.
Combining this with Gibbs transport gives a gradient estimate directly
for the raising intensity.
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


def rootUp (f : w.Frame) (β : ℝ) (i : ℕ) := Real.sqrt (up f β (site N i))

def skewCost (f : w.Frame) (β m D : ℝ) :=
  2*D^2/m^2 + 4*D/m^4*variance f β m

theorem skew_sum (f : w.Frame) (β : ℝ) (hm : 0 < m)
    (hd : ‖star w.A*w.A-w.A*star w.A‖ ≤ D)
    {ι : Type} (s : Finset ι) {x : ι → ℝ} (hx : Function.Injective x) :
    (∑ i ∈ s, (Real.sqrt (up f β (x i)) - Real.sqrt (down f β (x i)))^2) ≤
      skewCost f β m D := by
  apply (sum_le_sum (s:=s) fun i _ => skew_one f β (x i)).trans
  rw [sum_comm]
  apply le_trans _ (vector_average f β hm hd)
  exact sum_le_sum fun i _ => disjoint s hx (f.charge i)
    (mul_nonneg (f.prob_pos β i).le (sq_nonneg _))

theorem slope_upper (hβ : 0 < β) (ha : 0 < a) {i : ℕ} (hi : i ∈ range N) :
    slope N β a (site N i)^2 ≤ Real.exp (β*a) := by
  have hi' := mem_range.mp hi
  have hN : 0 < N := by omega
  have hu : (i:ℝ) ≤ N := by exact_mod_cast hi'.le
  have hs : |site N i| ≤ N/2 :=
    abs_le.mpr ⟨by unfold site; linarith [Nat.cast_nonneg (α:=ℝ) i],by unfold site; linarith⟩
  rw [slope,sq,←Real.exp_add,add_halves]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans ((shift_bound hN hs a).trans_eq (abs_of_pos ha))) hβ.le)

theorem gradient_one (f : w.Frame) (hβ : 0 < β) (ha : 0 < a)
    {i : ℕ} (hi : i ∈ range N) :
    gradient N β a (rootUp f β) i ^ 2 ≤
      2 * (defect f β a (site N i)^2 + Real.exp (β*a) *
        (Real.sqrt (up f β (site N i+1)) - Real.sqrt (down f β (site N i+1)))^2) := by
  let r := Real.sqrt (up f β (site N i+1)) - Real.sqrt (down f β (site N i+1))
  have he : gradient N β a (rootUp f β) i =
      defect f β a (site N i) - slope N β a (site N i)*r := by
    rw [gradient,rootUp,rootUp,site_next,defect]
    unfold r
    ring
  have hh := mul_le_mul_of_nonneg_right (slope_upper hβ ha hi) (sq_nonneg r)
  rw [he]
  change _ ≤ 2 * (defect f β a (site N i)^2 + Real.exp (β*a)*r^2)
  linarith only [sq_nonneg (defect f β a (site N i)+slope N β a (site N i)*r),hh]

def energy (f : w.Frame) (β a m D : ℝ) :=
  hs (error w β a)^2 + Real.exp (β*a)*skewCost f β m D

theorem gradient_sum (f : w.Frame) (hβ : 0 < β) (ha : 0 < a) (hm : 0 < m)
    (hd : ‖star w.A*w.A-w.A*star w.A‖ ≤ D) :
    (∑ i ∈ range N, gradient N β a (rootUp f β) i ^ 2) ≤ 2*energy f β a m D := by
  have hj : Function.Injective (fun i => site N i+1) :=
    fun _ _ he => site_injective N (add_right_cancel he)
  apply (sum_le_sum (s:=range N) fun _ hi => gradient_one f hβ ha hi).trans
  rw [←mul_sum,sum_add_distrib,←mul_sum,energy]
  exact mul_le_mul_of_nonneg_left (add_le_add (recursion f β a (range N) (site_injective _))
    (mul_le_mul_of_nonneg_left (skew_sum f β hm hd (range N) hj) (Real.exp_pos _).le))
      (by norm_num)

theorem comparison (f : w.Frame) (hn : 0 < N) (hβ : 0 < β) (ha : 0 < a) (hm : 0 < m)
    (hd : ‖star w.A*w.A-w.A*star w.A‖ ≤ D) :
    (∑ i ∈ range (N+1), (rootUp f β i-length N (rootUp f β)*gaussian N (β*a) i)^2) ≤
      4*pathCost N (β*a)*energy f β a m D := by
  have ht := mul_pos hβ ha
  have hp : 0 ≤ pathCost N (β*a) := by unfold pathCost; positivity
  apply (gaussian_comparison hn ht (rootUp f β) (fun _ => Real.sqrt_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (gradient_sum f hβ ha hm hd) hp)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  ring


end Squeezing.GraphEnergy.Gaussian.Balance
