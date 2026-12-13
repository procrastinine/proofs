module

public import Squeezing.GraphEnergyGaussianBalanceLattice

@[expose] public section

/-!
# From the intensity to the actual distribution of charge

The difference between the measured probability amplitude and the
sector intensity amplitude is controlled by a diagonal radial variance.
This also fixes the normalization of the comparison law.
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


theorem radial_one (f : w.Frame) (β q : ℝ) (hm : 0 < m) :
    (m * Real.sqrt (mass f β q)-Real.sqrt (up f β q))^2 ≤
      ∑ i, if f.charge i = q then f.prob β i*(row f i-m^2)^2 / m^2 else 0 := by
  let x := fun i => if f.charge i = q then Real.sqrt (f.prob β i)*m else 0
  have he : ∑ i, x i^2 = m^2 * mass f β q := by
    rw [mass,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold x
    split
    · rw [mul_pow,Real.sq_sqrt (f.prob_pos β i).le,mul_comm]
    norm_num
  have hh := sum_root univ x (column f β q w.A)
  rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hm.le,column_eq] at hh
  apply hh.trans
  refine sum_le_sum fun i _ => ?_
  unfold x column
  split
  · rw [←mul_sub,mul_pow,Real.sq_sqrt (f.prob_pos β i).le,row,
      show (∑ j, f.strength i j) = _ from f.square _ i,Magnet.expval_sq,
      le_div_iff₀ (sq_pos_of_pos hm),mul_assoc,sq_sub_sq, mul_pow,sub_sq_comm m,
      mul_comm ((‖w.A (f.B i)‖ + m)^2)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hm.le (le_add_of_nonneg_left (norm_nonneg _)) 2) (sq_nonneg _))
        (f.prob_pos β i).le
  norm_num

theorem radial_sum (f : w.Frame) (β : ℝ) (hm : 0 < m) :
    (∑ i ∈ range (N+1), (m*rootMass f β i-rootUp f β i)^2) ≤ variance f β m/m^2 := by
  apply (sum_le_sum (s:=range (N+1)) fun j _ => radial_one f β (site N j) hm).trans
  rw [sum_comm,variance,sum_div]
  exact sum_le_sum fun i _ => disjoint _ (site_injective N) (f.charge i)
    (div_nonneg (mul_nonneg (f.prob_pos β i).le (sq_nonneg _)) (sq_nonneg _))

def distance (f : w.Frame) (β a : ℝ) :=
  ∑ i ∈ range (N+1), (rootMass f β i - gaussian N (β*a) i)^2

theorem compare_mass {f : w.Frame} (hf : Lattice f) (hn : 0 < N)
    (hβ : 0 < β) (ha : 0 < a) (hm : 0 < m)
    (hd : ‖star w.A*w.A-w.A*star w.A‖ ≤ D) :
    distance f β a ≤ 4/m^2 * (variance f β m/m^2 + 4*pathCost N (β*a)*energy f β a m D) := by
  let c := length N (rootUp f β)
  have hh := normalize_bound (N:=N) (rootMass f β) (fun _ => Real.sqrt_nonneg _) (β*a) (c/m)
  simp only [rootMass_length hf,one_mul] at hh
  apply hh.trans
  have he (x y z : ℝ) : (x-c/m*z)^2 ≤ 2/m^2 * ((m*x-y)^2+(y-c*z)^2) := by
    field_simp
    nlinarith only [sq_nonneg ((m*x-y)-(y-c*z))]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (s:=range (N+1)) fun i _ =>
    he (rootMass f β i) (rootUp f β i) (gaussian N (β*a) i)) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [←mul_sum,sum_add_distrib,←mul_assoc,show 2*(2/m^2) = 4/m^2 by ring]
  exact mul_le_mul_of_nonneg_left (add_le_add (radial_sum f β hm)
    (comparison f hn hβ ha hm hd)) (by positivity)


end Squeezing.GraphEnergy.Gaussian.Balance
