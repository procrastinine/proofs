module

public import Squeezing.GraphEnergyGaussianBalanceBlock

@[expose] public section

/-!
# Summation of conditional radial and commutator errors

After summing over charge and measurement results, the squared radial
error of the paired blocks is exactly the original Gibbs radial error.
No commutation of the measurement with the state is needed.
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


theorem rms2_self {x : ℝ} (hx : 0 ≤ x) : rms2 x x = x := by
  rw [rms2,add_self_div_two,Real.sqrt_sq hx]

theorem intensity_radial (A X : Op N) (hm : 0 < m) :
    (m*hs X-intensity A X)^2 ≤ intensity (radial A m) X^2/m^2 := by
  have h₁ := norm_bound hs_nonneg hs_nonneg hm (hs_radial A X m)
  have h₂ := norm_bound hs_nonneg hs_nonneg hm (hs_radial A (star X) m)
  rw [hs_star] at h₂
  rw [intensity,←rms2_self (mul_nonneg hm.le hs_nonneg)]
  apply (rms2_sub _ _ _ _).trans
  rw [intensity_sq,div_right_comm,add_div _ _ (m^2)]
  exact div_le_div_of_nonneg_right (add_le_add h₁ h₂) (by norm_num)

theorem intensity_skew (A X : Op N) (hm : 0 < m)
    (hd : ‖star A*A-A*star A‖ ≤ D) :
    (intensity A X-intensity (star A) X)^2 ≤
      2*D^2/m^2 * hs X ^2 + 4*D/m^4 * intensity (radial A m) X^2 := by
  have hD := (norm_nonneg _).trans hd
  have h₁ := skew_bound hs_nonneg hs_nonneg hs_nonneg hm hD (hs_radial A X m) (hs_skew A X hd)
  have h₂ := skew_bound hs_nonneg hs_nonneg hs_nonneg hm hD (hs_radial A (star X) m)
    (hs_skew A (star X) hd)
  rw [hs_star] at h₂
  rw [intensity,intensity]
  apply (rms2_sub _ _ _ _).trans
  rw [intensity_sq]
  linarith only [h₁,h₂]

namespace Resolution

variable (s : Resolution w ι)

theorem intensity_total (hf : Lattice f) (β : ℝ) (T : Op N)
    (ht : ∀ l, Commute T (s.op l)) :
    ∑ l, ∑ i ∈ range (N+1), intensity T (s.block f β l (site N i))^2 =
      thermal w.H T β ^ 2 := by
  have h₁ (l : ι) (q : ℝ) : T*s.block f β l q =
      s.op l*(T*gibbsRoot w.H β)*slice f q := by
    rw [block,←mul_assoc,←mul_assoc,(ht l).eq,mul_assoc (s.op l)]
  have h₂ (l : ι) (q : ℝ) : T*star (s.block f β l q) =
      T*gibbsRoot w.H β*s.op l*slice f q := by rw [block_star,←mul_assoc,←mul_assoc]
  simp only [intensity_sq,h₂,h₁,←sum_div,sum_add_distrib,s.total_left hf,s.total_right hf,
    add_self_div_two,thermal_root w.hH]

theorem radial_total (hf : Lattice f) (β m : ℝ) :
    ∑ l, ∑ i ∈ range (N+1), intensity (radial w.A m) (s.block f β l (site N i))^2 =
      thermal w.H (radial w.A m) β ^ 2 := by
  apply s.intensity_total hf
  intro l
  have ha : Commute (star w.A) (s.op l) :=
    Commute.star_left (by rw [s.self]; exact s.raise l)
  exact (ha.mul_left (s.raise l)).sub_left
    (HybridQuench.commute_scalar (Commute.one_left _) _)

def root (f : w.Frame) (β : ℝ) (l : ι) (i : ℕ) := hs (s.block f β l (site N i))

def raised (f : w.Frame) (β : ℝ) (l : ι) (i : ℕ) := intensity w.A (s.block f β l (site N i))

theorem root_sum (hf : Lattice f) (β : ℝ) :
    ∑ l, ∑ i ∈ range (N+1), s.root f β l i ^ 2 = 1 := by
  rw [show (∑ l, ∑ i ∈ range (N+1), s.root f β l i ^ 2) =
    hs (gibbsRoot w.H β)^2 from s.total_left hf _,root_unit w.hH,one_pow]

end Resolution


end Squeezing.GraphEnergy.Gaussian.Balance
