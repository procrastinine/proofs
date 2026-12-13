module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Controlling a lifted phase by chord lengths

For a small increment of a continuous real argument, the defect between
that argument and its sine changes by at most a quadratic term and a
product of two chord lengths. The increment of the phase can be small
even when the argument itself winds around the circle many times.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology

namespace Kpz.Profile.Cut.Angle


def unit (x : ℝ) := Complex.exp ((x:ℂ) * Complex.I)

def defect (x : ℝ) := x - Real.sin x

def ratio (x y : ℝ) := (y-x)/(2-x-y)

def cost (ε x y : ℝ) :=
  2/ε * ‖unit y - unit x‖^2 + ε * ‖unit x - 1‖^2

@[simp] lemma unit_zero : unit 0 = 1 := by simp [unit]

@[simp] lemma norm_unit (x : ℝ) : ‖unit x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

@[simp] lemma unit_im (x : ℝ) : (unit x).im = Real.sin x :=
  Complex.exp_ofReal_mul_I_im x

lemma unit_add (x y : ℝ) : unit (x+y) = unit x * unit y := by
  rw [unit,Complex.ofReal_add,add_mul,Complex.exp_add]
  rfl

lemma chord (x y : ℝ) : ‖unit (y-x) - 1‖ = ‖unit y - unit x‖ := by
  conv_lhs => rw [← one_mul ‖_‖,← norm_unit x,← norm_mul,mul_sub,← unit_add,
    add_sub_cancel,mul_one]

@[simp] lemma defect_zero : defect 0 = 0 := by simp [defect]

lemma defect_small {x : ℝ} (hx : |x| ≤ 1) : |defect x| ≤ ‖unit x - 1‖ ^ 2 := by
  have h := Real.abs_sub_sin_le x
  have ha := abs_nonneg x
  have h2 : |x| ^ 2 ≤ |x| := by nlinarith
  have h3 : |x| ^ 3 ≤ |x| ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right h2 ha]
  have hs := Complex.abs_im_le_norm (unit x - 1)
  rw [Complex.sub_im,unit_im,Complex.one_im,sub_zero] at hs
  have h4 : |x| ≤ 2 * ‖unit x - 1‖ :=
    by linarith [abs_sub_abs_le_abs_sub x (Real.sin x)]
  unfold defect
  nlinarith [pow_le_pow_left₀ ha h4 2]

lemma defect_sub {x y : ℝ} (hxy : |y-x| ≤ 1) :
    |defect y - defect x| ≤ ‖unit y - unit x‖^2 + ‖unit x - 1‖ * ‖unit y - unit x‖ := by
  have h : defect y - defect x =
      defect (y-x) - ((unit x - 1) * (unit (y-x) - 1)).im := by
    rw [sub_mul,mul_sub,← unit_add,add_sub_cancel,mul_one,one_mul]
    simp only [Complex.sub_im,unit_im,Complex.one_im,defect]
    ring
  rw [h]
  refine (abs_sub _ _).trans ?_
  calc
    _ ≤ ‖unit (y-x) - 1‖^2 + ‖(unit x - 1) * (unit (y-x) - 1)‖ :=
      add_le_add (defect_small hxy) (Complex.abs_im_le_norm _)
    _ = _ := by rw [norm_mul,chord]

lemma ratio_pos {x y : ℝ} (h : x < y) (hy : y < 1) : 0 < ratio x y :=
  div_pos (sub_pos.mpr h) (by linarith)

lemma ratio_le_one {x y : ℝ} (h : x < y) (hy : y < 1) : ratio x y ≤ 1 :=
  (div_le_iff₀ (by linarith : 0 < 2-x-y)).mpr (by linarith)

lemma ratio_log {x y : ℝ} (h : x < y) (hy : y < 1) :
    ratio x y ≤ Real.log (1-x) - Real.log (1-y) := by
  have hx : 0 < 1-x := by linarith
  have hy' : 0 < 1-y := by linarith
  have hi := Real.log_le_sub_one_of_pos (div_pos hy' hx)
  rw [Real.log_div hy'.ne' hx.ne'] at hi
  calc
    _ ≤ (y-x)/(1-x) := div_le_div_of_nonneg_left (by linarith) hx (by linarith)
    _ = 1 - (1-y)/(1-x) := by field_simp; ring
    _ ≤ _ := by linarith

lemma defect_le_cost {ε x y : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hxy : |y-x| ≤ 1) :
    |defect y - defect x| ≤ cost ε x y := by
  refine (defect_sub hxy).trans ?_
  unfold cost
  set a := ‖unit y - unit x‖
  set b := ‖unit x - 1‖
  field_simp
  nlinarith [sq_nonneg (a - ε*b),mul_le_mul_of_nonneg_right hε' (sq_nonneg a),
    sq_nonneg (ε*b)]

end Kpz.Profile.Cut.Angle
