module

public import Squeezing.GraphEnergyGaussianBalanceConstants

@[expose] public section

/-!
# Volume scale for convergence of a polynomial test

For degree k it suffices that the graph error scale to the power k + 4
be little-o of the squared volume. This condition controls both terms
in the square-root comparison, with no prescribed rate of convergence
of the temperature.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

variable {n : ℕ → ℕ} {P : ∀ k, Mat (n k)} {J Jz β c u m θ D K : ℝ}
  {b U M Θ L R A : ℕ → ℝ}


def Small (n : ℕ → ℕ) (R : ℕ → ℝ) (k : ℕ) :=
  Tendsto (fun i => R i ^ (k+4)/(n i:ℝ)^2) atTop (𝓝 0)

theorem small_of_square {f : ℕ → ℝ}
    (h : Tendsto (fun i => f i^2) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  change Tendsto (fun i => |f i|) atTop (𝓝 0)
  simpa only [Real.sqrt_zero,Real.sqrt_sq_eq_abs] using h.sqrt

theorem Small.weaken {k d : ℕ} (h : Small n R k) (hr : ∀ᶠ i in atTop, 1 ≤ R i)
    (hd : d ≤ k) : Small n R d := by
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [hr] with i hi
    positivity
  filter_upwards [hr] with i hi
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hi (Nat.add_le_add_right hd 4)) (sq_nonneg _)

theorem Small.base {k : ℕ} (h : Small n R k) (hr : ∀ᶠ i in atTop, 1 ≤ R i) :
    Tendsto (fun i => R i^2/n i) atTop (𝓝 0) := by
  apply small_of_square
  exact (show Tendsto _ _ _ from h.weaken hr (Nat.zero_le k)).congr fun i => by ring

theorem Small.scaled {k : ℕ} (h : Small n R k) (hr : ∀ᶠ i in atTop, 1 ≤ R i)
    (hA : Tendsto A atTop (𝓝 D)) (hL : Tendsto L atTop (𝓝 K)) (hp : 0 < D) :
    Tendsto (fun i => Real.sqrt (A i * R i)^k * (L i * (R i^2/n i))) atTop (𝓝 0) := by
  apply small_of_square
  have hh := ((hA.pow k).mul (hL.pow 2)).mul
    (show Tendsto (fun i => R i ^ (k+4)/(n i:ℝ)^2) atTop (𝓝 0) from h)
  rw [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [hr,hA.eventually_const_lt hp] with i hi hA
  have hr' : 0 < R i := zero_lt_one.trans_le hi
  rw [mul_pow (Real.sqrt _ ^ k),←pow_mul,mul_comm k 2,pow_mul,
    Real.sq_sqrt (by positivity : 0 ≤ A i * R i)]
  ring

theorem test_limit {k : ℕ} (hn : Tendsto n atTop atTop) (hr : ∀ᶠ i in atTop, 1 ≤ R i)
    (h : Small n R k) (ht : 0 < θ) (hu : Tendsto Θ atTop (𝓝 θ))
    (hL : Tendsto L atTop (𝓝 K)) (hA : Tendsto A atTop (𝓝 D)) :
    Tendsto (fun i => testCost (n i) k (Θ i) (L i*(R i^2/n i))
      (A i) (Θ i/2) (R i)) atTop (𝓝 0) := by
  have hx := hL.mul (h.base hr)
  rw [mul_zero] at hx
  have hv := (((moment_bound_limit hu ht k).mul hx).sqrt.const_mul 2)
  rw [mul_zero,Real.sqrt_zero,mul_zero] at hv
  have hc : Tendsto (fun i => cutoff k (A i) (Θ i/2)) atTop (𝓝 (cutoff k D (θ/2))) :=
    ((hA.abs.add_const _).add_const 1).div (hu.div_const 2) (half_pos ht).ne'
  have hp : 0 < cutoff k D (θ/2) := by unfold cutoff; positivity
  have hs := h.scaled hr hc hL hp
  have hz := (tendsto_natCast_atTop_atTop.comp hn).const_div_atTop (1:ℝ)
  have hh := (hv.add hs).add hz
  rw [zero_add,zero_add] at hh
  exact hh


end Squeezing.GraphEnergy.Gaussian.Balance
