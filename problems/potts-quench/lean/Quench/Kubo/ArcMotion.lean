module

public import Quench.Kubo.ArcAnalytic

/-!
# Returning to real time and removing the free intervals
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Matrix NormedSpace Protocol
open scoped Matrix.Norms.Operator Classical

variable {I : Type*} [Fintype I] [DecidableEq I]
  {X Y D W : Matrix I I ℂ} {A B M F r s : ℝ} {z w : ℂ}

local notation "V" => EuclideanSpace ℂ I

def motion (X D : Matrix I I ℂ) (z : ℂ) :=
  exp ((-z) • X) * D * exp (z • X)

def freeReading (X Y D : Matrix I I ℂ) (z : ℂ) :=
  trace (motion X D z * exp Y) / massTrace X

theorem arc_motion (X Y D : Matrix I I ℂ) (r : ℝ) (z : ℂ) :
    arcTrace X Y D r z = protectedTrace X Y (motion X D z) r := by
  have he : exp (((r:ℂ)+z) • X) = exp (z • X) * exp (r • X) := by
    rw [add_comm,add_smul,RCLike.real_smul_eq_coe_smul (K := ℂ),
      Matrix.exp_add_of_commute _ _ (((Commute.refl X).smul_left _).smul_right _)]
    rfl
  have he' : exp (((r:ℂ)-z) • X) = exp (r • X) * exp ((-z) • X) := by
    rw [sub_eq_add_neg,add_smul,RCLike.real_smul_eq_coe_smul (K := ℂ),
      Matrix.exp_add_of_commute _ _ (((Commute.refl X).smul_left _).smul_right _)]
    rfl
  rw [arcTrace,he,he',protectedTrace,motion]
  simp only [← Matrix.mul_assoc]
  rw [trace_mul_cycle]
  simp only [Matrix.mul_assoc]

theorem motion_zero (X D : Matrix I I ℂ) : motion X D 0 = D := by
  simp [motion]

theorem arc_zero (X Y D : Matrix I I ℂ) (z : ℂ) :
    arcRatio X Y D 0 z = freeReading X Y D z := by
  simp [arcRatio,arc_motion,freeReading,protectedTrace]

variable [Nonempty I]

theorem imaginary_factor (hX : X.IsHermitian) (hz : z.re = 0) :
    TraceBound (toEuclideanLin (exp (z • X))) 0 1 := by
  have h := trace_gibbs_factor hX (massTrace_pos hX) le_rfl hz.ge
  simpa [hz] using h

theorem motion_factor (hX : X.IsHermitian)
    (hd : TraceBound (toEuclideanLin D) 0 F) (hz : z.re = 0) :
    TraceBound (toEuclideanLin (motion X D z)) 0 F := by
  simpa only [motion,add_zero,one_mul,mul_one] using matrix_factor_mul
    (matrix_factor_mul (imaginary_factor hX (z := -z) (by simp [hz])) hd)
    (imaginary_factor hX hz)

theorem free_error (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (h : TraceBound (toEuclideanLin (Y-X)) 0 M) (hd : TraceBound (toEuclideanLin D) 0 F)
    (hr : 0 ≤ r) (hr' : 2*r ≤ 1) (hz : z.re = 0) :
    ‖freeReading X Y D z - arcRatio X Y D r z‖ ≤ 2*r*M*F*Real.exp M := by
  have ha := massTrace_pos hX
  have hx := partition_growth hX (hY.sub hX) h
  rw [add_sub_cancel] at hx
  have hy : massTrace X ≤ Real.exp M * massTrace X :=
    le_mul_of_one_le_left ha.le (Real.one_le_exp_iff.mpr h.nonnegative)
  rw [freeReading,arcRatio,arc_motion,← sub_div,norm_div,Complex.norm_real,
    Real.norm_of_nonneg ha.le,div_le_iff₀ ha,mul_assoc _ (Real.exp M)]
  exact protect_error hX hY (by positivity) hy hx h hr hr' (motion_factor hX hd hz)

theorem free_diff (hX : X.IsHermitian) (hY : Y.IsHermitian) (hW : W.IsHermitian)
    (h : TraceBound (toEuclideanLin (Y-X)) 0 M)
    (h' : TraceBound (toEuclideanLin (W-X)) 0 M)
    (hw : TraceBound (toEuclideanLin (Y-W)) 0 B)
    (hd : TraceBound (toEuclideanLin D) 0 F) (hz : z.re = 0) :
    ‖freeReading X Y D z - freeReading X W D z‖ ≤ B*F*Real.exp M := by
  have ha := massTrace_pos hX
  have hu := partition_growth hX (hY.sub hX) h
  have hv := partition_growth hX (hW.sub hX) h'
  rw [add_sub_cancel] at hu hv
  rw [freeReading,freeReading,← sub_div,norm_div,Complex.norm_real,
    Real.norm_of_nonneg ha.le,div_le_iff₀ ha,mul_assoc _ (Real.exp M)]
  exact trace_bias_diff hW hY (by positivity) hv hu hw (motion_factor hX hd hz)

end Quench.Potts.Kubo
end
