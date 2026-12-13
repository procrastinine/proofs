module

public import Squeezing.GraphEnergyGaussianBalanceTotals
public import Squeezing.GraphEnergyGaussianBalanceGradient

@[expose] public section

/-!
# Joint charge gradient after a second measurement

The radial and skew estimates are applied before summing over outcomes.
All terms in the resulting bound depend only on the Hamiltonian, charge
and raising operator.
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


def jointEnergy (w : Magnet N) (β a m D : ℝ) :=
  hs (error w β a)^2 + Real.exp (β*a) *
    (2*D^2/m^2 + 4*D/m^4*thermal w.H (radial w.A m) β ^ 2)

namespace Resolution

variable (s : Resolution w ι)

def skew (f : w.Frame) (β : ℝ) (l : ι) (i : ℕ) :=
  s.raised f β l i - intensity (star w.A) (s.block f β l (site N i))

theorem radial_sum (hf : Lattice f) (β : ℝ) (hm : 0 < m) :
    ∑ l, ∑ i ∈ range (N+1), (m*s.root f β l i - s.raised f β l i)^2 ≤
      thermal w.H (radial w.A m) β ^ 2/m^2 := by
  apply (sum_le_sum (s:=univ) fun l _ => sum_le_sum (s:=range (N+1)) fun i _ =>
    intensity_radial w.A (s.block f β l (site N i)) hm).trans
  simp only [←sum_div,s.radial_total hf,le_refl]

theorem skew_sum (hf : Lattice f) (β : ℝ) (hm : 0 < m)
    (hd : ‖star w.A*w.A-w.A*star w.A‖ ≤ D) :
    ∑ l, ∑ i ∈ range (N+1), s.skew f β l i ^2 ≤
      2*D^2/m^2 + 4*D/m^4 * thermal w.H (radial w.A m) β ^ 2 := by
  apply (sum_le_sum (s:=univ) fun l _ => sum_le_sum (s:=range (N+1)) fun i _ =>
    intensity_skew w.A (s.block f β l (site N i)) hm hd).trans
  have hr := s.root_sum hf β
  unfold root at hr
  simp only [sum_add_distrib,←mul_sum,s.radial_total hf,hr,mul_one,le_refl]

theorem gradient_one (f : w.Frame) (hβ : 0 < β) (ha : 0 < a)
    (l : ι) {i : ℕ} (hi : i ∈ range N) :
    gradient N β a (s.raised f β l) i ^ 2 ≤
      2 * (s.move f β a l i ^2 + Real.exp (β*a) * s.skew f β l (i+1)^2) := by
  have he : gradient N β a (s.raised f β l) i =
      s.move f β a l i - slope N β a (site N i) * s.skew f β l (i+1) := by
    rw [gradient,move,skew,raised]
    ring
  have hh := mul_le_mul_of_nonneg_right (slope_upper hβ ha hi)
    (sq_nonneg (s.skew f β l (i+1)))
  rw [he]
  linarith only [sq_nonneg (s.move f β a l i+slope N β a (site N i)*s.skew f β l (i+1)),hh]

theorem gradient_sum (hf : Lattice f) (hβ : 0 < β) (ha : 0 < a) (hm : 0 < m)
    (hd : ‖star w.A*w.A-w.A*star w.A‖ ≤ D) :
    ∑ l, ∑ i ∈ range N, gradient N β a (s.raised f β l) i ^ 2 ≤
      2*jointEnergy w β a m D := by
  apply (sum_le_sum (s:=univ) fun l _ =>
    sum_le_sum (s:=range N) fun _ hi => s.gradient_one f hβ ha l hi).trans
  simp only [←mul_sum,sum_add_distrib,jointEnergy]
  refine mul_le_mul_of_nonneg_left (add_le_add (le_trans ?_ (s.move_total hf β a))
    (mul_le_mul_of_nonneg_left (le_trans ?_ (s.skew_sum hf β hm hd))
      (Real.exp_pos _).le)) (by norm_num)
  · exact sum_le_sum fun l _ => by rw [sum_range_succ]; exact le_add_of_nonneg_right (sq_nonneg _)
  · exact sum_le_sum fun l _ => by rw [sum_range_succ']; exact le_add_of_nonneg_right (sq_nonneg _)

end Resolution


end Squeezing.GraphEnergy.Gaussian.Balance
