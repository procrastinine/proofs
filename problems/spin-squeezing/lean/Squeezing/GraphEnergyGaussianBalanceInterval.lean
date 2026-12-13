module

public import Squeezing.GraphEnergyGaussianBalanceGaussian

@[expose] public section

/-!
# A lattice Poincaré bound for even and odd numbers of spins

The origin lies either on a vertex or halfway between two vertices. We
choose the lower central vertex as an anchor, apply the path bound on
both sides and put both energies in increasing charge order.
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


def site (N j : ℕ) : ℝ := j - (N:ℝ)/2

theorem site_next (N i : ℕ) : site N (i+1) = site N i+1 := by
  simp only [site,Nat.cast_add,Nat.cast_one]
  ring

theorem site_injective (N : ℕ) : Function.Injective (site N) := by
  intro i j h
  exact Nat.cast_injective (sub_left_inj.mp h)

theorem site_offset (N : ℕ) :
    -(1/2) ≤ site N (N/2) ∧ -(1/2) ≤ -site N (N/2) := by
  have h₁ : (N:ℝ) ≤ 2*(↑(N/2):ℝ)+1 := by exact_mod_cast (by omega : N ≤ 2*(N/2)+1)
  have h₂ : 2*(↑(N/2):ℝ) ≤ N := by exact_mod_cast (by omega : 2*(N/2) ≤ N)
  unfold site
  constructor <;> linarith only [h₁,h₂]

theorem right_half (hn : 0 < N) (ht : 0 < θ) (v : ℕ → ℝ) :
    let m := N/2
    (∑ i ∈ range (N-m+1), weight N θ (site N (m+i))*(v (m+i)-v m)^2) ≤
      pathCost N θ * ∑ i ∈ range (N-m),
        weight N θ (site N (m+i))*(v (m+i+1)-v (m+i))^2 := by
  let m := N/2
  have h := gaussian_path hn ht (site_offset N).1 (Nat.sub_le N m) (fun i => v (m+i))
  have he (i : ℕ) : site N (N/2+i) = site N (N/2)+i := by
    rw [site,site,Nat.cast_add]
    ring
  dsimp only
  simp_rw [he]
  simp only [Nat.add_zero,←Nat.add_assoc] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by unfold pathCost; positivity)
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (weight_le hn ht (site_offset _).1 i) (sq_nonneg _)

theorem left_half (hn : 0 < N) (ht : 0 < θ) (v : ℕ → ℝ) :
    let m := N/2
    (∑ i ∈ range m, weight N θ (site N i)*(v i-v m)^2) ≤
      pathCost N θ * ∑ i ∈ range m,
        weight N θ (site N i)*(v (i+1)-v i)^2 := by
  let m := N/2
  have h := gaussian_path hn ht (site_offset N).2 (Nat.div_le_self N 2) (fun i => v (m-i))
  have he (i : ℕ) (hi : i ≤ m) : weight N θ (site N (m-i)) =
      weight N θ (-site N m+i) := by
    rw [←weight_neg N θ (site N (m-i)),site,site,Nat.cast_sub hi]
    congr 1
    ring
  have h₁ : (∑ i ∈ range m, weight N θ (site N i)*(v i-v m)^2) =
      ∑ i ∈ range (m+1), weight N θ (-site N m+i)*(v (m-i)-v (m-0))^2 := by
    have ha : (∑ i ∈ range (m+1), weight N θ (site N i)*(v i-v m)^2) =
        ∑ i ∈ range m, weight N θ (site N i)*(v i-v m)^2 := by
      rw [sum_range_succ]
      simp
    rw [←ha,←sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.add_sub_cancel,he i (Nat.le_of_lt_succ (mem_range.mp hi)),Nat.sub_zero]
  have h₂ : (∑ i ∈ range m, weight N θ (site N i)*(v (i+1)-v i)^2) =
      ∑ i ∈ range m, weight N θ (-site N m+i+1)*(v (m-(i+1))-v (m-i))^2 := by
    rw [←sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [show m-1-i+1=m-i by omega,show m-1-i=m-(i+1) by omega,he _ (by omega),
      Nat.cast_add,Nat.cast_one,←add_assoc,sub_sq_comm]
  exact h₁.trans_le (h.trans_eq (congrArg (pathCost N θ * ·) h₂.symm))

theorem poincare (hn : 0 < N) (ht : 0 < θ) (v : ℕ → ℝ) :
    (∑ i ∈ range (N+1), weight N θ (site N i)*(v i-v (N/2))^2) ≤
      pathCost N θ * ∑ i ∈ range N,
        weight N θ (site N i)*(v (i+1)-v i)^2 := by
  have h := add_le_add (left_half hn ht v) (right_half hn ht v)
  rw [←mul_add,←sum_range_add,←sum_range_add,
    ←Nat.add_assoc,Nat.add_sub_of_le (Nat.div_le_self N 2)] at h
  exact h


end Squeezing.GraphEnergy.Gaussian.Balance
