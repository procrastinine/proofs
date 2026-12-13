module

public import Squeezing.GraphEnergyGaussianBalanceAdaptiveSlice

@[expose] public section

/-!
# A measurement-independent bound for each charge gradient

The transport error at the lower endpoint of an edge and the skew
and radial terms at its upper endpoint suffice to control the change
of every centered raising vector across that edge.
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


def levelSkew (f : w.Frame) (β m D : ℝ) (i : ℕ) :=
  2*D^2/m^2 * mass f β (site N i) + 4*D/m^4 * levelVariance f β m i

def levelEnergy (f : w.Frame) (β a m D : ℝ) (i : ℕ) :=
  2*(hs (error w β a * slice f (site N i))^2 +
    Real.exp (β*a)*levelSkew f β m D (i+1))

theorem levelEnergy_sum (hf : Lattice f) (β a m : ℝ) (hd : 0 ≤ D) :
    ∑ i ∈ range N, levelEnergy f β a m D i ≤ 2*jointEnergy w β a m D := by
  have hb : ∑ i ∈ range N, levelSkew f β m D (i+1) ≤
      ∑ i ∈ range (N+1), levelSkew f β m D i := by
    rw [sum_range_succ']
    apply le_add_of_nonneg_right
    have hm := mass_nonneg f β (site N 0)
    unfold levelSkew levelVariance
    positivity
  simp only [levelSkew,sum_add_distrib,←mul_sum,total_mass hf,levelVariance_sum hf,mul_one] at hb
  have hr : ∑ i ∈ range N, hs (error w β a * slice f (site N i))^2 ≤ hs (error w β a)^2 := by
    have hh := slice_total hf (error w β a)
    rw [sum_range_succ] at hh
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq hh
  simp only [levelEnergy,levelSkew,sum_add_distrib,←mul_sum,jointEnergy]
  exact mul_le_mul_of_nonneg_left
    (add_le_add hr (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)) (by norm_num)

namespace Resolution

variable (s : Resolution w ι)

theorem gradient_site (f : w.Frame) (hβ : 0 < β) (ha : 0 < a) (hm : 0 < m)
    (hd : ‖star w.A*w.A-w.A*star w.A‖ ≤ D) {i : ℕ} (hi : i ∈ range N) :
    ∑ l, gradient N β a (s.centered f β a m l) i ^ 2 ≤ levelEnergy f β a m D i := by
  have he (l : ι) :
      gradient N β a (s.centered f β a m l) i = gradient N β a (s.raised f β l) i :=
    gradient_center _ _ _ _ _ _
  simp only [he]
  apply (sum_le_sum (s:=univ) fun l _ => s.gradient_one f hβ ha l hi).trans
  simp only [←mul_sum,sum_add_distrib,levelEnergy]
  exact mul_le_mul_of_nonneg_left (add_le_add (s.move_site f β a i)
    (mul_le_mul_of_nonneg_left (s.skew_site f β hm hd (i+1)) (Real.exp_pos _).le)) (by norm_num)

end Resolution


end Squeezing.GraphEnergy.Gaussian.Balance
