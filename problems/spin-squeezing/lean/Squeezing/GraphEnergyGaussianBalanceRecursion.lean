module

public import Squeezing.GraphEnergyGaussianBalanceSectors

@[expose] public section

/-!
# A square-root recursion for neighboring charge intensities

The reverse triangle inequality compresses all transitions between two
sectors into a comparison of the corresponding intensities. Errors at
distinct charges occupy disjoint matrix entries, so their squares sum
to at most the squared Hilbert–Schmidt error.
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


theorem sum_root {ι : Type} (s : Finset ι) (x y : ι → ℝ) :
    (Real.sqrt (∑ i ∈ s, x i ^ 2) - Real.sqrt (∑ i ∈ s, y i ^ 2)) ^ 2 ≤
      ∑ i ∈ s, (x i-y i)^2 := by
  have hx : 0 ≤ ∑ i ∈ s, x i^2 := by positivity
  have hy : 0 ≤ ∑ i ∈ s, y i^2 := by positivity
  have h := Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq s x y)
  rw [Real.sqrt_mul hx] at h
  simp only [sub_sq,Real.sq_sqrt hx,Real.sq_sqrt hy,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,mul_assoc,←Finset.mul_sum]
  linarith only [h]

def slope (N : ℕ) (β a q : ℝ) := Real.exp (β*shift N a q/2)

def defect (f : w.Frame) (β a q : ℝ) :=
  Real.sqrt (up f β q) - slope N β a q * Real.sqrt (down f β (q+1))

theorem one_sector (f : w.Frame) (β a q : ℝ) :
    defect f β a q ^ 2 ≤ ∑ i, ∑ j, if f.charge i = q then
      minor f β a i j ^ 2 * f.strength i j else 0 := by
  have h := sum_root Finset.univ (source f β q) (fun e => slope N β a q * target f β q e)
  have hs : 0 < slope N β a q := Real.exp_pos _
  simp only [mul_pow,←Finset.mul_sum,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hs.le,←up_eq,←down_eq] at h
  apply h.trans_eq
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : f.charge i = q
  · simp only [source,target,hi,ite_true,minor,slope,Magnet.Frame.strength]
    ring
  simp [source,target,hi]

theorem disjoint {ι : Type} (s : Finset ι) {x : ι → ℝ} (hx : Function.Injective x)
    (q : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    (∑ i ∈ s, if q = x i then y else 0) ≤ y := by
  by_cases h : ∃ i ∈ s, q = x i
  · obtain ⟨i,hi,rfl⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi (fun j _ hj => ite_eq_right (fun he => hj (hx he).symm)),
      ite_eq_left rfl]
  push Not at h
  rw [Finset.sum_eq_zero fun i hi => ite_eq_right (h i hi)]
  exact hy

theorem recursion (f : w.Frame) (β a : ℝ)
    {ι : Type} (s : Finset ι) {x : ι → ℝ} (hx : Function.Injective x) :
    (∑ i ∈ s, defect f β a (x i)^2) ≤ hs (error w β a)^2 := by
  apply (Finset.sum_le_sum (s:=s) fun k _ => one_sector f β a (x k)).trans
  rw [error_square f,Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun j _ =>
    disjoint s hx (f.charge i) (mul_nonneg (sq_nonneg _) (sq_nonneg _))


end Squeezing.GraphEnergy.Gaussian.Balance
