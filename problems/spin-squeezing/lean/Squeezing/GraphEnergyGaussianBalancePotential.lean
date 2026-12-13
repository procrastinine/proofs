module

public import Squeezing.GraphEnergyGaussianBalanceGrowth

@[expose] public section

/-!
# A quadratic lower bound for the discrete Gaussian potential

Completing squares in the Gaussian gradient produces a coefficient
at each charge. Its quadratic part dominates the squared rescaled
charge, up to a constant independent of the number of spins.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

open Finset
variable {N i k : ℕ} {θ x y t z β a : ℝ}


def halfEdge (N : ℕ) (θ : ℝ) (i : ℕ) :=
  Real.exp (θ/(2*N) * (site N i-1/2))

def potential (N : ℕ) (θ : ℝ) (i : ℕ) :=
  1-halfEdge N θ (i+1) + (halfEdge N θ i^2-halfEdge N θ i)

def stiffness (θ : ℝ) := (Real.exp (-θ)*θ)^2/8

def allowance (θ : ℝ) := stiffness θ + Real.exp θ*θ/2

theorem stiffness_pos (ht : 0 < θ) : 0 < stiffness θ := by unfold stiffness; positivity

theorem allowance_pos (ht : 0 < θ) : 0 < allowance θ :=
  add_pos (stiffness_pos ht) (by positivity)

theorem halfEdge_next (N : ℕ) (β a : ℝ) (i : ℕ) :
    halfEdge N (β*a) (i+1) = slope N β a (site N i) := by
  rw [halfEdge,site_next,slope,shift_eq]
  congr 1
  ring

theorem exp_chord (x y : ℝ) : Real.exp y - Real.exp x ≤ (y-x)*Real.exp y := by
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x-y)) (Real.exp_pos y).le
  rw [←Real.exp_add,sub_add_cancel] at he
  linarith only [he]

theorem exp_lower_sq (ht : 0 < θ) (hx : -θ ≤ x) :
    (Real.exp (-θ)*x)^2 ≤ (Real.exp x-1)^2 := by
  rw [sq_le_sq]
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg (by positivity : 0 ≤ Real.exp (-θ)*x)]
    apply le_trans _ (le_abs_self _)
    have ha := mul_le_of_le_one_left h (Real.exp_le_one_iff.mpr (by linarith : -θ ≤ 0))
    linarith only [ha,Real.add_one_le_exp x]
  rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h)]
  apply le_trans _ (neg_le_abs _)
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [←Real.exp_add,neg_add_cancel,Real.exp_zero] at hh
  linarith only [hh,mul_le_mul_of_nonpos_right (Real.exp_le_exp.mpr hx) h]

theorem halfEdge_bounds (hn : 0 < N) (ht : 0 < θ) (hi : i ∈ range (N+1)) :
    -θ ≤ θ/(2*N) * (site N i-1/2) ∧ θ/(2*N) * (site N (i+1)-1/2) ≤ θ := by
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hu : (i:ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
  rw [site_next,site]
  constructor <;> field_simp <;> linarith [Nat.cast_nonneg (α:=ℝ) i]

theorem halfEdge_diff (hn : 0 < N) (ht : 0 < θ) (hi : i ∈ range (N+1)) :
    N * (halfEdge N θ (i+1)-halfEdge N θ i) ≤ Real.exp θ*θ/2 := by
  have hx : θ/(2*N) * (site N (i+1)-1/2) - θ/(2*N) * (site N i-1/2) = θ/(2*N) := by
    rw [site_next]
    ring
  have hp : 0 < θ/(2*N) := by positivity
  have hh := exp_chord (θ/(2*N) * (site N i-1/2)) (θ/(2*N) * (site N (i+1)-1/2))
  rw [hx] at hh
  apply (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (halfEdge_bounds hn ht hi).2) hp.le)) (Nat.cast_nonneg N)).trans_eq
  field_simp


theorem halfEdge_force (hn : 0 < N) (ht : 0 < θ) (hi : i ∈ range (N+1)) :
    stiffness θ * (coordinate N i^2 - 1) ≤ N * (halfEdge N θ i-1)^2 := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (exp_lower_sq ht (halfEdge_bounds hn ht hi).1)
    (Nat.cast_nonneg N))
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  rw [coordinate,mul_pow,step_sq,stiffness]
  field_simp
  nlinarith only [hN,sq_nonneg (site N i-1)]

theorem potential_lower (hn : 0 < N) (ht : 0 < θ) (hi : i ∈ range (N+1)) :
    stiffness θ * coordinate N i^2 ≤ N * potential N θ i + allowance θ := by
  rw [potential,allowance]
  linarith only [halfEdge_force hn ht hi,halfEdge_diff hn ht hi]

end Squeezing.GraphEnergy.Gaussian.Balance
