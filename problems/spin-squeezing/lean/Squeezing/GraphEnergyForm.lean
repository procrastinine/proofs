module

public import Squeezing.GraphEnergyPauli
public import Squeezing.GraphEnergyMatrix

@[expose] public section

/-!
# Positivity of the quadratic spin map

Each positive spatial matrix has a real symmetric square root. The
image of its square under a single spin component is a sum of squares
of Hermitian local fields. In particular the spin map is monotone in
each of the three spatial matrices separately.
-/

noncomputable section
namespace Squeezing.GraphEnergy
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open scoped InnerProductSpace

open QuarticThermal CollectiveTraces

variable {N : ℕ} {A : Single} {T S x y z X' Y' Z' : Mat N}

theorem scale_add (a b : ℂ) (D : Op N) : (a+b) • D = a • D + b • D :=
  add_smul a b D

theorem scale_neg (a : ℂ) (D : Op N) : (-a) • D = -(a • D) := neg_smul a D

theorem scale_sum (a : Fin N → ℂ) (D : Op N) : (∑ i, a i) • D = ∑ i, a i • D := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [sum_apply,smul_apply,Finset.sum_smul]

theorem component_add (A : Single) (S T : Mat N) :
    component A (S+T) = component A S + component A T := by
  simp only [component,Matrix.add_apply,Complex.ofReal_add,scale_add,Finset.sum_add_distrib]

theorem component_neg (A : Single) (T : Mat N) :
    component A (-T) = -component A T := by
  simp only [component,Matrix.neg_apply,Complex.ofReal_neg,scale_neg,
    Finset.sum_neg_distrib]

theorem component_scale (A : Single) (T : Mat N) (b : ℝ) :
    component A (b • T) = (b:ℂ) • component A T := by
  simp only [component,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_mul,
    Finset.smul_sum,smul_smul]

theorem V_add (x y z X' Y' Z' : Mat N) :
    V (x+X') (y+Y') (z+Z') = V x y z + V X' Y' Z' := by
  rw [V,V,V,component_add,component_add,component_add]
  abel

theorem V_neg (x y z : Mat N) : V (-x) (-y) (-z) = -V x y z := by
  rw [V,V,component_neg,component_neg,component_neg]
  abel

theorem V_scale (x y z : Mat N) (b : ℝ) :
    V (b • x) (b • y) (b • z) = (b:ℂ) • V x y z := by
  rw [V,V,component_scale,component_scale,component_scale]
  exact (congrArg (· + (b:ℂ) • component Z z)
    (smul_add (b:ℂ) (component X x) (component Y y)).symm).trans
      (smul_add (b:ℂ) (component X x + component Y y) (component Z z)).symm

theorem eval_sum {ι : Type*} [Fintype ι] (F : ι → Op N) (v : Space N) :
    expval (∑ i, F i) v = ∑ i, expval (F i) v := by
  simp only [expval,sum_apply,inner_sum,Complex.re_sum]

theorem eval_neg (D : Op N) (v : Space N) : expval (-D) v = -expval D v := by
  simp only [expval,neg_apply,inner_neg_right,Complex.neg_re]

theorem eval_sub (D E : Op N) (v : Space N) : expval (D-E) v = expval D v-expval E v := by
  simp only [expval,sub_apply,inner_sub_right,Complex.sub_re]

theorem eval_one (v : Space N) : expval 1 v = ‖v‖^2 := Ward.norm_square v

theorem evaluate (x y z : Mat N) (v : Space N) :
    expval (V x y z) v = expval (component X x) v + expval (component Y y) v +
      expval (component Z z) v := by rw [V,form_add,form_add]

theorem component_rows (A : Single) (T : Mat N) :
    component A T = ∑ i, site A i * row A (T i) := by
  simp only [component,row,Finset.mul_sum,GibbsSymmetry.mul_scalar]

theorem row_product (A : Single) (u : Fin N → ℝ) :
    row A u * row A u = ∑ i, ∑ j,
      ((u i:ℂ)*(u j:ℂ)) • (site A i * site A j) := by
  unfold row
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum,GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,smul_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (u j:ℂ)]

theorem component_square (A : Single) (hs : T.IsSymm) :
    component A (T^2) = ∑ i, row A (T i) * row A (T i) := by
  simp only [component,sq,Matrix.mul_apply,Complex.ofReal_sum,Complex.ofReal_mul,
    scale_sum,row_product]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [hs.apply i k]

theorem component_norms (ha : Axis A) (hs : T.IsSymm) (v : Space N) :
    expval (component A (T^2)) v = ∑ i, ‖row A (T i) v‖^2 := by
  rw [component_square A hs,eval_sum]
  exact Finset.sum_congr rfl fun i _ => square_form (ha.row_star (T i)) v

theorem component_nonneg (ha : Axis A) (hp : T.PosSemidef) (v : Space N) :
    0 ≤ expval (component A T) v := by
  obtain ⟨S,hS,rfl⟩ := symmetric_root hp
  rw [component_norms ha hS]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem component_mono (ha : Axis A) (hp : (T-S).PosSemidef) (v : Space N) :
    expval (component A S) v ≤ expval (component A T) v := by
  have hh := component_nonneg ha hp v
  rw [sub_eq_add_neg,component_add,component_neg,form_add,eval_neg] at hh
  linarith only [hh]

theorem V_mono (hx : (X'-x).PosSemidef) (hy : (Y'-y).PosSemidef)
    (hz : (Z'-z).PosSemidef) (v : Space N) :
    expval (V x y z) v ≤ expval (V X' Y' Z') v := by
  rw [evaluate,evaluate]
  exact add_le_add (add_le_add (component_mono x_axis hx v) (component_mono y_axis hy v))
    (component_mono z_axis hz v)

end Squeezing.GraphEnergy
