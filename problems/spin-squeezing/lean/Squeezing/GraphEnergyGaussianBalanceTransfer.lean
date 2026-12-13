module

public import Squeezing.GraphEnergyGaussianBalancePair

@[expose] public section

/-!
# Transport after observing an additional spin quantity

The forward and adjoint errors are the projections of a single
Hilbert–Schmidt operator on its left and right. Summing over the
measurement outcomes incurs no loss.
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


theorem factored (f : w.Frame) (β a q : ℝ) (Z : Op N) :
    w.A*(Z*slice f q) - (slope N β a q:ℂ) • (Z*slice f (q+1)*w.A) =
      (w.A*Z - Z*w.A*tilt w β a)*slice f q := by
  rw [sub_mul,mul_assoc (Z*w.A),slice_tilt,mul_scalar,
    mul_assoc Z (slice f (q+1)),slice_raise]
  simp only [mul_assoc]

namespace Resolution
variable (s : Resolution w ι)

theorem error_left (f : w.Frame) (β a q : ℝ) (l : ι) :
    w.A*s.block f β l q - (slope N β a q:ℂ) • (s.block f β l (q+1)*w.A) =
      s.op l*error w β a*slice f q := by
  rw [block,block,factored,error,←mul_assoc w.A,(s.raise l).eq,mul_sub]
  simp only [mul_assoc]

theorem tilt_commutes (β a : ℝ) (l : ι) : Commute (tilt w β a) (s.op l) := by
  have h₁ : Commute (bias w a) (s.op l) := HybridQuench.commute_scalar (s.charge l) _
  have h₂ : Commute (band w a) (s.op l) :=
    h₁.add_left (HybridQuench.commute_scalar (Commute.one_left _) _)
  exact (HybridQuench.commute_scalar h₂ _).exp_left

theorem error_right (f : w.Frame) (β a q : ℝ) (l : ι) :
    w.A*star (s.block f β l q) -
      (slope N β a q:ℂ) • (star (s.block f β l (q+1))*w.A) =
      error w β a*s.op l*slice f q := by
  rw [s.block_star,s.block_star,factored]
  apply congrArg (fun T : Op N => T*slice f q)
  rw [error,sub_mul]
  simp only [mul_assoc]
  rw [(s.tilt_commutes β a l).eq,←mul_assoc w.A (s.op l),(s.raise l).eq,mul_assoc]

def move (f : w.Frame) (β a : ℝ) (l : ι) (i : ℕ) :=
  intensity w.A (s.block f β l (site N i)) - slope N β a (site N i) *
    intensity (star w.A) (s.block f β l (site N (i+1)))

theorem move_square (f : w.Frame) (β a : ℝ) (l : ι) (i : ℕ) :
    s.move f β a l i ^2 ≤ (hs (s.op l*error w β a*slice f (site N i))^2 +
      hs (error w β a*s.op l*slice f (site N i))^2)/2 := by
  rw [move,site_next,←s.error_left,←s.error_right]
  exact edge_pair _ _ _ (Real.exp_pos _).le

theorem move_total (hf : Lattice f) (β a : ℝ) :
    ∑ l, ∑ i ∈ range (N+1), s.move f β a l i ^2 ≤ hs (error w β a)^2 := by
  apply (sum_le_sum (s:=univ) fun l _ =>
    sum_le_sum (s:=range (N+1)) fun i _ => s.move_square f β a l i).trans
  simp only [←sum_div,sum_add_distrib,s.total_left hf,s.total_right hf]
  exact (add_self_div_two _).le

end Resolution


end Squeezing.GraphEnergy.Gaussian.Balance
