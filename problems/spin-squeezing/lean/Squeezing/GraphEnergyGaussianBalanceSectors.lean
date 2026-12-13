module

public import Squeezing.GraphEnergyGaussianBalanceRoot

@[expose] public section

/-!
# Thermal mass in each charge sector

The raising and lowering intensities at adjacent charges are sums over
the same pairs of eigenvectors. The only difference is which endpoint
of each transition supplies the Gibbs weight.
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


def atCharge (f : w.Frame) (β q : ℝ) (T : Op N) :=
  ∑ i, if f.charge i = q then f.prob β i * expval T (f.B i) else 0

def up (f : w.Frame) (β q : ℝ) := atCharge f β q (star w.A*w.A)

def down (f : w.Frame) (β q : ℝ) := atCharge f β q (w.A*star w.A)

def mass (f : w.Frame) (β q : ℝ) :=
  ∑ i, if f.charge i = q then f.prob β i else 0

def source (f : w.Frame) (β q : ℝ) (e : f.ι × f.ι) :=
  if f.charge e.1 = q then Real.sqrt (f.prob β e.1) * ‖f.entry w.A e.1 e.2‖ else 0

def target (f : w.Frame) (β q : ℝ) (e : f.ι × f.ι) :=
  if f.charge e.1 = q then Real.sqrt (f.prob β e.2) * ‖f.entry w.A e.1 e.2‖ else 0

theorem up_eq (f : w.Frame) (β q : ℝ) :
    up f β q = ∑ e, source f β q e ^ 2 := by
  rw [up,atCharge,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : f.charge i = q
  · simp only [h,ite_true,source,mul_pow,Real.sq_sqrt (f.prob_pos β i).le,←Finset.mul_sum,
      f.square]
  simp [source,h]

theorem target_charge (f : w.Frame) (β q : ℝ) (i j : f.ι) :
    target f β q (i,j) = if f.charge j = q+1 then
      Real.sqrt (f.prob β j) * ‖f.entry w.A i j‖ else 0 := by
  rcases eq_or_ne (f.strength i j) 0 with he|he
  · have hz : ‖f.entry w.A i j‖ = 0 := sq_eq_zero_iff.mp he
    simp [target,hz]
  simp [target,f.charge_support i j he]

theorem down_eq (f : w.Frame) (β q : ℝ) :
    down f β (q+1) = ∑ e, target f β q e ^ 2 := by
  rw [down,atCharge,Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : f.charge j = q+1
  · simp only [h,ite_true,target_charge,mul_pow,Real.sq_sqrt (f.prob_pos β j).le,
      ←Finset.mul_sum,f.reverse_square]
  simp [target_charge,h]

theorem up_nonneg (f : w.Frame) (β q : ℝ) : 0 ≤ up f β q := by
  rw [up_eq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem down_nonneg (f : w.Frame) (β q : ℝ) : 0 ≤ down f β q := by
  rw [←sub_add_cancel q 1,down_eq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem mass_nonneg (f : w.Frame) (β q : ℝ) : 0 ≤ mass f β q :=
  Finset.sum_nonneg fun i _ => ite_nonneg (f.prob_pos β i).le le_rfl


end Squeezing.GraphEnergy.Gaussian.Balance
