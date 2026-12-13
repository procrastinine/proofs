module

public import Squeezing.GraphEnergyGaussianBalanceRatio

@[expose] public section

/-!
# Recovering the normalized Gaussian law

A nonnegative vector is closest to a positive unit vector at their
scalar product. Using the norm of the original vector as coefficient
instead costs at most a factor two in squared distance. This removes
the central amplitude from the Gaussian comparison.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

open Finset
variable {n N : ℕ} {C θ d : ℝ}
variable {β a : ℝ}


def length (N : ℕ) (x : ℕ → ℝ) := Real.sqrt (∑ i ∈ range (N+1), x i ^2)

def gaussian (N : ℕ) (θ : ℝ) (i : ℕ) :=
  amplitude N θ i / length N (amplitude N θ)

theorem length_pos (N : ℕ) (θ : ℝ) : 0 < length N (amplitude N θ) := by
  unfold length
  exact Real.sqrt_pos.mpr (sum_pos (fun i _ => sq_pos_of_pos (amplitude_pos _ _ _))
    ⟨0,mem_range.mpr (Nat.succ_pos _)⟩)

theorem length_sq (N : ℕ) (x : ℕ → ℝ) : length N x ^ 2 = ∑ i ∈ range (N+1), x i ^2 :=
  Real.sq_sqrt (by positivity)

theorem gaussian_pos (N : ℕ) (θ : ℝ) (i : ℕ) : 0 < gaussian N θ i :=
  div_pos (amplitude_pos _ _ _) (length_pos _ _)

theorem gaussian_unit (N : ℕ) (θ : ℝ) :
    ∑ i ∈ range (N+1), gaussian N θ i ^ 2 = 1 := by
  simp only [gaussian,div_pow,←sum_div,←length_sq]
  exact div_self (sq_pos_of_pos (length_pos N θ)).ne'

theorem normalize_bound (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (θ c : ℝ) :
    (∑ i ∈ range (N+1), (x i - length N x * gaussian N θ i)^2) ≤
      2 * ∑ i ∈ range (N+1), (x i - c * gaussian N θ i)^2 := by
  let p := ∑ i ∈ range (N+1), x i * gaussian N θ i
  have hp : 0 ≤ p := sum_nonneg fun i _ => mul_nonneg (hx i) (gaussian_pos _ _ _).le
  have hu : p ≤ length N x := by
    have hh := sum_mul_sq_le_sq_mul_sq (range (N+1)) x (gaussian N θ)
    rw [gaussian_unit,mul_one] at hh
    exact Real.le_sqrt_of_sq_le hh
  have he (d : ℝ) :
      (∑ i ∈ range (N+1), (x i-d*gaussian N θ i)^2) =
        length N x ^2 - 2*d*p + d^2 := by
    simp only [sub_sq,mul_pow,show ∀ i, 2*x i*(d*gaussian N θ i) =
      2*d*(x i*gaussian N θ i) by intro i; ring,
      sum_add_distrib,sum_sub_distrib,←mul_sum,gaussian_unit,mul_one,length_sq]
    rfl
  rw [he,he]
  nlinarith only [sq_nonneg (c-p),mul_nonneg hp (sub_nonneg.mpr hu)]

theorem gaussian_comparison (hn : 0 < N) (ht : 0 < β*a) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∑ i ∈ range (N+1), (x i - length N x * gaussian N (β*a) i)^2) ≤
      2 * (pathCost N (β*a) * ∑ i ∈ range N, gradient N β a x i ^ 2) := by
  let c := anchor N (β*a) x
  have h := normalize_bound (N:=N) x hx (β*a) (c * length N (amplitude N (β*a)))
  have he (i : ℕ) : c * length N (amplitude N (β*a)) * gaussian N (β*a) i =
      c * amplitude N (β*a) i := by
    rw [gaussian,mul_assoc,mul_div_cancel₀ _ (length_pos _ _).ne']
  simp_rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_left (anchored hn ht x) (by norm_num))


end Squeezing.GraphEnergy.Gaussian.Balance
