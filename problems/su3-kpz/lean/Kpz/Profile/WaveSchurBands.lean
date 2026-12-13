module

public import Kpz.Profile.WaveSchurSmooth
public import Kpz.Profile.WaveSchurBracket
public import Kpz.Profile.WaveSchurPrimitive

/-!
# Differentiating the tridiagonal shift
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology
open ContinuousLinearMap
open scoped lp InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Schur.HalfLine

open UniformColour.Certificate.Square.Circle
variable {b : ℝ → ℕ → ℝ} (h : ScalarFlow b) {x : ℝ}

include h


lemma right_square (hx : 0 ≤ x) :
    uOp b x * star (uOp b x) = 1 - cOp b x * cOp b x := by
  apply ext std
  rintro (_|i)
  · rw [mul_apply_eq_comp,u_zero,map_zero,_root_.sub_apply,one_apply_eq_self,mul_apply_eq_comp,
      c_diag h hx 0,h.boundary x hx,one_smul,c_diag h hx 0,h.boundary x hx,one_smul,sub_self]
  · rw [mul_apply_eq_comp,u_back h hx,ContinuousLinearMap.map_smul_of_tower,u_std h hx,
      _root_.sub_apply,one_apply_eq_self,mul_apply_eq_comp,c_diag h hx (i+1),
      ContinuousLinearMap.map_smul_of_tower,c_diag h hx (i+1),smul_smul,← sq,rad_sq h hx i]
    module

lemma left_square (hx : 0 ≤ x) :
    star (uOp b x) * uOp b x = 1 - bOp b x * bOp b x := by
  apply ext std
  intro i
  rw [mul_apply_eq_comp,u_std h hx,ContinuousLinearMap.map_smul_of_tower,u_back h hx,
    _root_.sub_apply,one_apply_eq_self,mul_apply_eq_comp,b_diag h hx i,
    ContinuousLinearMap.map_smul_of_tower,b_diag h hx i,smul_smul,← sq,rad_sq h hx i]
  module

lemma through (hx : 0 ≤ x) : cOp b x * uOp b x = uOp b x * bOp b x := by
  apply ext std
  intro i
  rw [mul_apply_eq_comp,u_std h hx,ContinuousLinearMap.map_smul_of_tower,c_diag h hx (i+1),
    mul_apply_eq_comp,b_diag h hx i,ContinuousLinearMap.map_smul_of_tower,u_std h hx]
  module

lemma commute (hx : 0 ≤ x) : bOp b x * cOp b x = cOp b x * bOp b x := by
  apply ext std
  intro i
  rw [mul_apply_eq_comp,c_diag h hx i,ContinuousLinearMap.map_smul_of_tower,b_diag h hx i,
    mul_apply_eq_comp,b_diag h hx i,ContinuousLinearMap.map_smul_of_tower,c_diag h hx i]
  module

lemma B_deriv (hx : 0 ≤ x) : HasDerivWithinAt (bOp b)
    ((1 - bOp b x * bOp b x) * cOp b x - star (uOp b x) * bOp b x * uOp b x)
    (Ici 0) x := by
  refine operator_deriv std (R:=fun t => (1 - bOp b t * bOp b t) * cOp b t -
    star (uOp b t) * bOp b t * uOp b t) ?_ ?_ hx
  · exact (((continuousOn_const.sub ((b_cont h).mul (b_cont h))).mul (c_cont h)).sub
      (((u_cont h).star.mul (b_cont h)).mul (u_cont h)))
  intro t ht i
  refine (((h.deriv t ht i).smul_const (std i)).congr
    (fun _ hy => b_diag h hy i) (b_diag h ht i)).congr_deriv ?_
  simp only [_root_.sub_apply,mul_apply_eq_comp,b_diag h ht _,c_diag h ht _,u_std h ht,
    u_back h ht,ContinuousLinearMap.map_smul_of_tower,one_apply_eq_self,velocity]
  match_scalars
  linear_combination b t (i+2) * rad_sq h ht i

lemma C_deriv (hx : 0 ≤ x) : HasDerivWithinAt (cOp b)
    (uOp b x * cOp b x * star (uOp b x) - (1-cOp b x*cOp b x) * bOp b x)
    (Ici 0) x := by
  refine operator_deriv std (R:=fun t => uOp b t * cOp b t * star (uOp b t) -
    (1 - cOp b t * cOp b t) * bOp b t) ?_ ?_ hx
  · exact ((((u_cont h).mul (c_cont h)).mul (u_cont h).star).sub
      ((continuousOn_const.sub ((c_cont h).mul (c_cont h))).mul (b_cont h)))
  intro t ht i
  refine (((c_deriv h ht i).smul_const (std i)).congr
    (fun _ hy => c_diag h hy i) (c_diag h ht i)).congr_deriv ?_
  cases i with
  | zero =>
    simp only [_root_.sub_apply,mul_apply_eq_comp,b_diag h ht _,c_diag h ht _,u_zero,
      map_zero,h.boundary t ht,ContinuousLinearMap.map_smul_of_tower,one_apply_eq_self,cSpeed]
    module
  | succ i =>
    simp only [_root_.sub_apply,mul_apply_eq_comp,b_diag h ht _,c_diag h ht _,u_std h ht,
      u_back h ht,ContinuousLinearMap.map_smul_of_tower,one_apply_eq_self,cSpeed,velocity]
    match_scalars
    linear_combination -b t i * rad_sq h ht i

lemma U_deriv (hx : 0 ≤ x) : HasDerivWithinAt (uOp b)
    ((bOp b x * uOp b x - uOp b x * cOp b x) * bOp b x)
    (Ici 0) x := by
  refine operator_deriv std (R:=fun t =>
    (bOp b t * uOp b t - uOp b t * cOp b t) * bOp b t) ?_ ?_ hx
  · exact (((b_cont h).mul (u_cont h)).sub ((u_cont h).mul (c_cont h))).mul (b_cont h)
  intro t ht i
  refine (((u_deriv h ht i).smul_const (std (i+1))).congr
    (fun _ hy => u_std h hy i) (u_std h ht i)).congr_deriv ?_
  simp only [_root_.sub_apply,mul_apply_eq_comp,b_diag h ht _,c_diag h ht _,u_std h ht,
    ContinuousLinearMap.map_smul_of_tower,slopeU]
  module

end Kpz.Profile.Schur.HalfLine
