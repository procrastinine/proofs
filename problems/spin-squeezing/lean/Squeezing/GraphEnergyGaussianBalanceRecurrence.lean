module

public import Squeezing.GraphEnergyGaussianBalanceBoundary

@[expose] public section

/-!
# Gaussian moments on a finite spin lattice

Summing the edge estimates and accounting for the two endpoints yields
the ordinary Gaussian moment recurrence up to a constant times the
lattice spacing.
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


def recurrenceCost (θ : ℝ) (k : ℕ) :=
  (localCost θ k + (1+Real.exp θ)*4) * momentBound θ (k+3)

theorem flux_sum (hn : 0 < N) (ht : 0 < θ) (k : ℕ) :
    |(flux N θ k (N+1)-flux N θ k 0) -
      step N * (((k:ℝ)+1)*gaussianAverage N θ k - θ*gaussianAverage N θ (k+2))| ≤
      localCost θ k*step N^2*momentBound θ (k+3) := by
  have he (i : ℕ) :
      |(flux N θ k (i+1)-flux N θ k i) - step N*probability N θ i *
        (((k:ℝ)+1)*coordinate N i^k - θ*coordinate N i^(k+2))| ≤
      localCost θ k*step N^2*(probability N θ i*(growth (coordinate N i)^(k+3))^2) := by
    rw [flux,flux,coordinate_next,add_sub_cancel_right]
    exact derivative_estimate (step_pos hn) (step_le hn)
      (probability_nonneg _ _ _) (probability_nonneg _ _ _) ht (probability_ratio _ _ _)
      (probability_move hn ht i) k
  have h := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=range (N+1)) fun i _ => he i)
  rw [sum_sub_distrib,sum_range_sub,←mul_sum] at h
  have hp := localCost_nonneg ht k
  apply le_trans _ (mul_le_mul_of_nonneg_left (gaussian_growth hn ht (k+3))
    (by positivity : 0 ≤ localCost θ k*step N^2))
  apply le_trans _ h
  rw [gaussianAverage,gaussianAverage,mul_sum,mul_sum,←sum_sub_distrib,mul_sum]
  exact le_of_eq (congrArg (fun x : ℝ => |flux N θ k (N+1) - flux N θ k 0 - x|)
    (sum_congr rfl fun i _ => by ring))

theorem recurrence (hn : 0 < N) (ht : 0 < θ) (k : ℕ) :
    |θ*gaussianAverage N θ (k+2) - ((k:ℝ)+1)*gaussianAverage N θ k| ≤
      recurrenceCost θ k*step N := by
  have hs := step_pos hn
  apply (mul_le_mul_iff_right₀ hs).mp
  rw [←abs_of_pos hs,←abs_mul,abs_of_pos hs]
  let x := step N*(((k:ℝ)+1)*gaussianAverage N θ k - θ*gaussianAverage N θ (k+2))
  let b := flux N θ k (N+1)-flux N θ k 0
  have he : step N*(θ*gaussianAverage N θ (k+2) - ((k:ℝ)+1)*gaussianAverage N θ k) =
      b-x-b := by unfold x; ring
  rw [he]
  apply ((abs_sub _ _).trans (add_le_add (flux_sum hn ht k) (boundary_flux hn ht k))).trans_eq
  unfold recurrenceCost
  ring

theorem gaussian_zero (N : ℕ) (θ : ℝ) : gaussianAverage N θ 0 = 1 := by
  simp [gaussianAverage,probability_sum]

theorem gaussian_first (N : ℕ) (θ : ℝ) : gaussianAverage N θ 1 = 0 := by
  have hr : gaussianAverage N θ 1 = -gaussianAverage N θ 1 := by
    rw [gaussianAverage,←sum_neg_distrib,←sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have hu := Nat.le_of_lt_succ (mem_range.mp hi)
    have he : site N (N-i) = -site N i := by
      rw [site,site,Nat.cast_sub hu]
      ring
    rw [Nat.add_sub_cancel,coordinate,he,mul_neg,pow_one,probability,gaussian,amplitude,
      he,bell,neg_sq,mul_neg,pow_one]
    rfl
  linarith only [hr]


end Squeezing.GraphEnergy.Gaussian.Balance
