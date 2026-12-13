module

public import Squeezing.GraphEnergyGaussianBalanceAdaptiveEnergy
public import Squeezing.GraphEnergyGaussianBalanceEnvelopeNorm

@[expose] public section

/-!
# Uniform control of the centered raising intensities

The gradient estimate is local in charge. Applying it to the largest
outcome norm therefore gives both an unweighted estimate and one
weighted by squared charge via the discrete oscillator inequality.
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


def largestCost (θ m C K E : ℝ) :=
  2*(8*(1+1/θ)*E + 2*(K/m^2+m^2*C))

def adaptiveCenterCost (θ m C K E : ℝ) :=
  largestCost θ m C K E + (2*E + allowance θ*largestCost θ m C K E)/stiffness θ

variable {K r C E : ℝ}

theorem weighted_norm (hn : 0 < N) (ht : 0 < β*a) (x : ℕ → ℝ)
    (hb : ∑ i ∈ range (N+1), x i^2 ≤ C*(r^2/N))
    (hg : ∑ i ∈ range N, gradient N β a x i ^ 2 ≤ 2*(E*(r/N)^2)) :
    ∑ i ∈ range (N+1), (1+coordinate N i^2)*x i^2 ≤
      (C+(2*E+allowance (β*a)*C)/stiffness (β*a))*(r^2/N) := by
  simp only [add_mul (1:ℝ),one_mul,sum_add_distrib]
  rw [add_mul]
  refine add_le_add hb ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ (stiffness_pos ht),mul_comm _ (stiffness _)]
  apply ((oscillator hn ht x).trans (add_le_add
    (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left hb (allowance_pos ht).le))).trans_eq
  field_simp

theorem adaptive_center (s : ℕ → Resolution w ι) (hf : Lattice f) (hn : 0 < N)
    (hβ : 0 < β) (ha : 0 < a) (hm : 0 < m)
    (hd : ‖star w.A*w.A-w.A*star w.A‖ ≤ D)
    (hv : thermal w.H (radial w.A m) β ^ 2 ≤ K * (r^2/N))
    (hc : ∀ j, (s j).distance f β a ≤ C * (r^2/N))
    (he : jointEnergy w β a m D ≤ E * (r/N)^2) :
    (∑ i ∈ range (N+1), (1+coordinate N i^2) * ∑ l, (s i).centered f β a m l i ^ 2) ≤
      adaptiveCenterCost (β*a) m C K E * (r^2/N) := by
  let x := fun j => (s j).centered f β a m
  let B := 2*((K*(r^2/N))/m^2 + m^2*(C*(r^2/N)))
  have hb (j : ℕ) : ∑ l, ∑ i ∈ range (N+1), x j l i ^ 2 ≤ B :=
    ((s j).centered_norm hf β a hm).trans (mul_le_mul_of_nonneg_left
      (add_le_add (div_le_div_of_nonneg_right hv (sq_nonneg _))
        (mul_le_mul_of_nonneg_left (hc j) (sq_nonneg m))) (by norm_num))
  have ht := mul_pos hβ ha
  obtain ⟨e,hx,hb',hg⟩ := envelope hn ht x hb
    (fun j _ hi => (s j).gradient_site f hβ ha hm hd hi)
  have hh := (levelEnergy_sum hf β a m ((norm_nonneg _).trans hd)).trans
    (mul_le_mul_of_nonneg_left he (by norm_num))
  have hu : ∑ i ∈ range (N+1), e i ^ 2 ≤ largestCost (β*a) m C K E * (r^2/N) := by
    apply (hb'.trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 4))
        (show 0 ≤ pathCost N (β*a) by unfold pathCost; positivity)) le_rfl)
        (by norm_num))).trans_eq
    unfold largestCost pathCost B
    field_simp
    ring
  apply le_trans _ (weighted_norm hn ht e hu (hg.trans hh))
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hx i hi) (by positivity)


end Squeezing.GraphEnergy.Gaussian.Balance
