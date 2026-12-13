module

public import Squeezing.GraphEnergyGaussianBalanceSkew
public import Squeezing.GraphEnergyGaussianBalanceRecursion

@[expose] public section

/-!
# A small radial variance controls the difference of sector norms

The comparison works with unnormalized raising operators whose typical
amplitude is any positive number. Only diagonal radial fluctuations in a
joint frame are needed.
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


variable {m : ℝ}

theorem scaled_skew {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : 0 < m)
    (he : |x^2-y^2| ≤ D) :
    (x-y)^2 ≤ 2*D^2/m^2 + 4*D/m^4*(x^2-m^2)^2 := by
  have hh : |(x/m)^2-(y/m)^2| ≤ D/m^2 := by
    rw [div_pow,div_pow,←sub_div,abs_div,abs_of_nonneg (sq_nonneg m)]
    exact div_le_div_of_nonneg_right he (sq_nonneg _)
  have h := scalar_skew (div_nonneg hx hm.le) (div_nonneg hy hm.le) hh
  field_simp at h ⊢
  linarith only [h]

def variance (f : w.Frame) (β m : ℝ) :=
  ∑ i, f.prob β i * (row f i-m^2)^2

theorem variance_le (f : w.Frame) (β m : ℝ) : variance f β m ≤ errorMass f β m := by
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (f.prob_pos β i).le
  exact le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))

theorem vector_variance (f : w.Frame) (i : f.ι) (hm : 0 < m)
    (hd : ‖star w.A*w.A-w.A*star w.A‖ ≤ D) :
    (‖w.A (f.B i)‖ - ‖star w.A (f.B i)‖)^2 ≤
      2*D^2/m^2 + 4*D/m^4*(row f i-m^2)^2 := by
  have he := (abs_expval_le _ _ (f.B.norm_eq_one i)).trans hd
  have hh := Magnet.expval_sq (star w.A) (f.B i)
  rw [star_star] at hh
  rw [Magnet.expval_sub,Magnet.expval_sq,hh] at he
  rw [row,show (∑ j, f.strength i j) = _ from f.square _ i,Magnet.expval_sq]
  exact scaled_skew (norm_nonneg _) (norm_nonneg _) hm he

def vectorCost (f : w.Frame) (β : ℝ) (i : f.ι) :=
  f.prob β i * (‖w.A (f.B i)‖ - ‖star w.A (f.B i)‖)^2

theorem vector_average (f : w.Frame) (β : ℝ) (hm : 0 < m)
    (hd : ‖star w.A*w.A-w.A*star w.A‖ ≤ D) :
    ∑ i, vectorCost f β i ≤ 2*D^2/m^2 + 4*D/m^4*variance f β m := by
  apply (Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (vector_variance f i hm hd) (f.prob_pos β i).le).trans_eq
  simp only [variance,mul_add,Finset.sum_add_distrib,mul_left_comm (f.prob β _) (4*D/m^4),
    ←Finset.mul_sum,←Finset.sum_mul,f.prob_sum,one_mul]

def column (f : w.Frame) (β q : ℝ) (T : Op N) (i : f.ι) :=
  if f.charge i = q then Real.sqrt (f.prob β i)*‖T (f.B i)‖ else 0

theorem column_eq (f : w.Frame) (β q : ℝ) (T : Op N) :
    ∑ i, column f β q T i ^2 = atCharge f β q (star T*T) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [column,Magnet.expval_sq]
  split
  · rw [mul_pow,Real.sq_sqrt (f.prob_pos β i).le]
  norm_num

theorem skew_one (f : w.Frame) (β q : ℝ) :
    (Real.sqrt (up f β q) - Real.sqrt (down f β q))^2 ≤
      ∑ i, if f.charge i = q then vectorCost f β i else 0 := by
  have hh := sum_root Finset.univ (column f β q w.A) (column f β q (star w.A))
  rw [column_eq,column_eq,star_star] at hh
  apply hh.trans_eq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [column,column]
  split
  · rw [←mul_sub,mul_pow,Real.sq_sqrt (f.prob_pos β i).le]
    rfl
  norm_num


end Squeezing.GraphEnergy.Gaussian.Balance
