module

public import Squeezing.GraphEnergyGaussianBalanceOscillator
public import Squeezing.GraphEnergyGaussianBalanceJointLaw

@[expose] public section

/-!
# Second-moment control of the centered raising intensity

Subtracting a multiple of the Gaussian does not change the gradient.
We choose the multiple using the measured marginal, so that the
remaining radial error can be estimated directly.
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


theorem square_pair (x y : ℝ) : (x-y)^2 ≤ 2*(x^2+y^2) := by
  linarith only [sq_nonneg (x+y)]

def centerCost (θ m C K E : ℝ) :=
  (2*E + allowance θ * (2*(K/m^2 + m^2*C))) / stiffness θ

namespace Resolution

variable (s : Resolution w ι)

def misfit (f : w.Frame) (β m : ℝ) (l : ι) (i : ℕ) :=
  m*s.root f β l i - s.raised f β l i

def offset (f : w.Frame) (β a : ℝ) (l : ι) (i : ℕ) :=
  s.root f β l i - s.marginal f β l * gaussian N (β*a) i

def centered (f : w.Frame) (β a m : ℝ) (l : ι) (i : ℕ) :=
  s.raised f β l i - m*s.marginal f β l * gaussian N (β*a) i

theorem centered_norm (hf : Lattice f) (β a : ℝ) (hm : 0 < m) :
    (∑ l, ∑ i ∈ range (N+1), s.centered f β a m l i ^ 2) ≤
      2 * (thermal w.H (radial w.A m) β ^ 2 /m^2 + m^2*s.distance f β a) := by
  have he (l : ι) (i : ℕ) : s.centered f β a m l i ^ 2 ≤
      2*((m*s.root f β l i-s.raised f β l i)^2 + m^2*s.offset f β a l i ^2) := by
    rw [←mul_pow]
    apply le_trans _ (square_pair _ _)
    rw [sub_sq_comm]
    unfold offset centered
    exact le_of_eq (by ring)
  apply (sum_le_sum (s:=univ) fun l _ => sum_le_sum (s:=range (N+1)) fun i _ =>
    he l i).trans
  simp only [sum_add_distrib,←mul_sum]
  exact mul_le_mul_of_nonneg_left (add_le_add (s.radial_sum hf β hm) le_rfl) (by norm_num)

theorem centered_weight (hf : Lattice f) (hn : 0 < N) (ht : 0 < β*a)
    (hm : 0 < m) {C K E r : ℝ}
    (hv : thermal w.H (radial w.A m) β ^ 2 ≤ K * (r^2/N))
    (hd : s.distance f β a ≤ C * (r^2/N))
    (hg : ∑ l, ∑ i ∈ range N, gradient N β a (s.raised f β l) i ^ 2 ≤
      2*(E*(r/N)^2)) :
    (∑ l, ∑ i ∈ range (N+1), coordinate N i^2 * s.centered f β a m l i ^ 2) ≤
      centerCost (β*a) m C K E * (r^2/N) := by
  have hh := sum_le_sum (s:=univ) fun l _ =>
    oscillator hn ht (s.centered f β a m l)
  have he (l : ι) (i : ℕ) :
      gradient N β a (s.centered f β a m l) i = gradient N β a (s.raised f β l) i :=
    gradient_center _ _ _ _ _ _
  simp only [he,sum_add_distrib,←mul_sum] at hh
  have hx := (s.centered_norm hf β a hm).trans (mul_le_mul_of_nonneg_left
    (add_le_add (div_le_div_of_nonneg_right hv (sq_nonneg m))
      (mul_le_mul_of_nonneg_left hd (sq_nonneg m))) (by norm_num))
  rw [centerCost,div_mul_eq_mul_div,le_div_iff₀ (stiffness_pos ht),mul_comm _ (stiffness _)]
  apply (hh.trans (add_le_add (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left hx (allowance_pos ht).le))).trans_eq
  field_simp

end Resolution


end Squeezing.GraphEnergy.Gaussian.Balance
