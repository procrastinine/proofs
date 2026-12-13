module

public import Squeezing.GraphEnergyGaussianBalanceMoment

@[expose] public section

/-!
# Converting a root-density estimate to polynomial tests

The linear error is paired with the reference Gaussian. The quadratic
error needs a cutoff, outside which the excess above the Gaussian is
bounded by the physical probability itself. Only the physical law
therefore needs an exponential tail estimate.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

open Finset
variable {N k : ℕ} {θ K r z D : ℝ}


def cutoff (k : ℕ) (D z : ℝ) := (|D|+(k:ℝ)+1)/z

theorem coordinate_bound (hn : 0 < N) {i : ℕ} (hi : i ∈ range (N+1)) :
    |coordinate N i| ≤ N := by
  have hh : (i:ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
  have hg : |site N i| ≤ N := by
    rw [site]
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) i],by linarith⟩
  rw [coordinate,abs_mul,abs_of_pos (step_pos hn)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (step_le hn)).trans hg

theorem beyond (hn : 0 < N) (hz : 0 < z) (hr : Real.log N ≤ r)
    (hr' : 0 ≤ r) {x : ℝ} (hx : |x| ≤ N) (h : Real.sqrt (cutoff k D z*r) < |x|) :
    |x|^k ≤ (1/(N:ℝ))*Real.exp (z*x^2-D*r) := by
  have ht : cutoff k D z * r ≤ x^2 := by
    have hu := pow_le_pow_left₀ (Real.sqrt_nonneg _) h.le 2
    rw [Real.sq_sqrt (by unfold cutoff; positivity),sq_abs] at hu
    exact hu
  rw [cutoff,div_mul_eq_mul_div,div_le_iff₀ hz] at ht
  apply (pow_le_pow_left₀ (abs_nonneg _) hx k).trans
  have hN : 0 < (N:ℝ) := by positivity
  rw [one_div,le_inv_mul_iff₀ hN,←pow_succ',←Real.exp_log (pow_pos hN (k+1)),
    Real.log_pow,Real.exp_le_exp,Nat.cast_succ]
  linarith only [ht,mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (k:ℝ)+1),
    mul_le_mul_of_nonneg_right (le_abs_self D) hr']

theorem weighted_one (hn : 0 < N) (hz : 0 < z) (hr : Real.log N ≤ r)
    (hr' : 0 ≤ r) {x : ℝ} (hx : |x| ≤ N) (k : ℕ) (D : ℝ)
    {p g : ℝ} (hp : 0 ≤ p) (hg : 0 ≤ g) :
    |p-g^2| * |x|^k ≤ 2*(g*|x|^k*|Real.sqrt p-g|) +
      Real.sqrt (cutoff k D z*r)^k*(Real.sqrt p-g)^2 +
      (1/(N:ℝ))*(p*Real.exp (z*x^2-D*r)) := by
  let u := Real.sqrt p-g
  have he : p-g^2 = 2*g*u+u^2 := by
    unfold u
    nlinarith only [Real.sq_sqrt hp]
  rcases le_or_gt |x| (Real.sqrt (cutoff k D z*r)) with hi|hi
  · have hu : |p-g^2| ≤ 2*g*|u|+u^2 := by
      rw [he]
      apply (abs_add_le _ _).trans_eq
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*g),abs_of_nonneg (sq_nonneg u)]
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ |x|^k)).trans
    change _ ≤ 2*(g*|x|^k*|u|)+_*u^2
    linarith only [mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) hi k) (sq_nonneg u)]
  rcases le_total p (g^2) with hpg|hpg
  · have hu : |p-g^2| ≤ 2*g*|u| := by
      rw [abs_of_nonpos (sub_nonpos.mpr hpg),he]
      linarith only [sq_nonneg u,mul_le_mul_of_nonneg_left (neg_le_abs u) hg]
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ |x|^k)).trans_eq
    unfold u
    ring
  apply le_add_of_nonneg_of_le (by positivity)
  rw [abs_of_nonneg (sub_nonneg.mpr hpg)]
  have hu := beyond hn hz hr hr' hx (k:=k) (D:=D)
  apply (mul_le_mul (sub_le_self p (sq_nonneg _)) (hu hi) (by positivity) hp).trans_eq
  ring


end Squeezing.GraphEnergy.Gaussian.Balance
