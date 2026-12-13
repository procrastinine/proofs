module

public import Squeezing.GraphEnergyGaussianBalanceCentered
public import Squeezing.GraphEnergyGaussianBalanceJointWeighted

@[expose] public section

/-!
# Charge weighting of the radial error

The unweighted mean square radial error is smaller than the final
distance estimate by a factor of the graph rate. A cutoff at a
squared charge proportional to that rate spends precisely this factor.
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


theorem intensity_le {A : Op N} (hA : ‖A‖ ≤ 1) (X : Op N) :
    intensity A X ≤ hs X := by
  have hh (Y : Op N) : hs (A*Y)^2 ≤ hs Y^2 :=
    pow_le_pow_left₀ hs_nonneg (hs_mul_left.trans (mul_le_of_le_one_left hs_nonneg hA)) 2
  apply le_of_sq_le_sq _ hs_nonneg
  have h₂ := hh (star X)
  rw [hs_star] at h₂
  rw [intensity_sq]
  linarith only [hh X,h₂]

namespace Resolution

variable (s : Resolution w ι)

variable {r z K : ℝ}

theorem misfit_le (f : w.Frame) (β : ℝ) (hm : 0 ≤ m) (hu : m ≤ 1)
    (hA : ‖w.A‖ ≤ 1) (l : ι) (i : ℕ) : s.misfit f β m l i ^ 2 ≤ s.law f β l i := by
  have hx : 0 ≤ s.root f β l i := hs_nonneg
  have hy : 0 ≤ s.raised f β l i := intensity_nonneg _ _
  have hh : s.raised f β l i ≤ s.root f β l i := intensity_le hA _
  rw [s.law_eq,sq_le_sq,abs_of_nonneg hx,misfit,abs_le]
  constructor <;> linarith only [mul_nonneg hm hx,hy,hh,mul_le_of_le_one_left hx hu]

theorem misfit_one (f : w.Frame) (hn : 0 < N) (β D : ℝ) (hm : 0 ≤ m) (hu : m ≤ 1)
    (hA : ‖w.A‖ ≤ 1) (hz : 0 < z) (hr : Real.log N ≤ r) (hr' : 0 ≤ r)
    (l : ι) {i : ℕ} (hi : i ∈ range (N+1)) :
    coordinate N i ^ 2 * s.misfit f β m l i ^ 2 ≤
      cutoff 2 D z*r * s.misfit f β m l i ^ 2 +
        (1/(N:ℝ)) * (s.law f β l i * Real.exp (z*coordinate N i^2-D*r)) := by
  have hp : 0 ≤ s.law f β l i := by rw [s.law_eq]; exact sq_nonneg _
  have hc : 0 ≤ cutoff 2 D z*r := by unfold cutoff; positivity
  rcases le_or_gt |coordinate N i| (Real.sqrt (cutoff 2 D z*r)) with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa only [sq_abs,Real.sq_sqrt hc] using pow_le_pow_left₀ (abs_nonneg _) h 2
  apply le_add_of_nonneg_of_le (by positivity)
  have ht := beyond hn hz hr hr' (coordinate_bound hn hi) h
  rw [sq_abs] at ht
  apply (mul_le_mul ht (s.misfit_le f β hm hu hA l i) (sq_nonneg _)
    (by positivity)).trans_eq
  ring

theorem misfit_sum (hf : Lattice f) (hn : 0 < N) (hm : 0 < m) (hu : m ≤ 1)
    (hA : ‖w.A‖ ≤ 1) (hz : 0 < z) (hr : Real.log N ≤ r) (hr' : 1 ≤ r)
    (he : ∑ i, f.prob β i * Real.exp (z * Gaussian.charge f i ^ 2) ≤ Real.exp (D*r))
    (hv : thermal w.H (radial w.A m) β ^ 2 ≤ K * (r/N)) :
    ∑ l, ∑ i ∈ range (N+1), coordinate N i ^ 2 * s.misfit f β m l i ^ 2 ≤
      (cutoff 2 D z*K/m^2 + 1) * (r^2/N) := by
  have hr₀ := zero_le_one.trans hr'
  apply (sum_le_sum (s:=univ) fun l _ => sum_le_sum (s:=range (N+1)) fun _ hi =>
    s.misfit_one f hn β D hm.le hu hA hz hr hr₀ l hi).trans
  simp only [sum_add_distrib,←mul_sum]
  have hd := (s.radial_sum hf β hm).trans (div_le_div_of_nonneg_right hv (sq_nonneg _))
  have hh := mul_le_mul_of_nonneg_left (s.exponential_cost hf he) (by positivity : 0 ≤ 1/(N:ℝ))
  rw [mul_one] at hh
  apply (add_le_add (mul_le_mul_of_nonneg_left hd (by unfold cutoff; positivity :
    0 ≤ cutoff 2 D z*r)) (hh.trans (div_le_div_of_nonneg_right (one_le_pow₀ hr' (n:=2))
      (Nat.cast_nonneg N)))).trans_eq
  ring

end Resolution


end Squeezing.GraphEnergy.Gaussian.Balance
