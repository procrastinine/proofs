module

public import Squeezing.DiffuseQuench

@[expose] public section

/-!
# Exact minimum noise under a linear shear
-/

noncomputable section
namespace Squeezing.DiffuseSpin
open Filter ChainOperators Exchange Mixed
open scoped Topology InnerProductSpace

variable {N : ℕ} {p : ℝ}

open GraphEnergy SpinTraces HybridCasimir OAT TowerIdentity Velocity GuardHilbert Conjecture
open Ward hiding ad
variable {H A : Op N} {k : ℕ} {J R t : ℝ}
open MixedNoise GraphEnergy.Thermal
variable {B : Op N}

def quadratic (s u v : ℝ) := u^2 + (s*u+v)^2
def root (s : ℝ) := 2 / (Real.sqrt (4+s^2) + |s|)
def side (s : ℝ) := if 0 ≤ s then (1:ℝ) else -1

theorem root_pos (s : ℝ) : 0 < root s := by unfold root;positivity

theorem side_mul (s : ℝ) : side s * |s| = s := by
  unfold side
  split
  · rename_i h
    rw [one_mul,abs_of_nonneg h]
  rename_i h
  rw [abs_of_neg (not_le.mp h),neg_one_mul,neg_neg]

theorem side_sq (s : ℝ) : side s ^2 = 1 := by unfold side;split <;> norm_num

theorem root_identity (s : ℝ) : root s ^ 2 + |s| * root s = 1 := by
  have hs := Real.sq_sqrt (show 0 ≤ 4+s^2 by positivity)
  rw [root]
  field_simp
  linarith only [hs,sq_abs s]

theorem shear_factor (s u v : ℝ) :
    root s * (quadratic s u v - (root s)^2 * (u^2+v^2)) =
      |s| * (u + side s * root s * v)^2 := by
  have hr := root_identity s
  have hh := side_mul s
  have hj := side_sq s
  have he : root s * (1 + s^2 - root s^2) = |s| := by
    linear_combination (|s|-root s)*hr - root s*sq_abs s
  have hf : root s * (1 - root s^2) = |s| * (root s)^2 := by
    linear_combination -root s*hr
  unfold quadratic
  linear_combination u^2*he + v^2*hf - |s| *root s^2*v^2*hj - 2*u*v*root s*hh

theorem shear_lower (s : ℝ) {u v : ℝ} (h : u^2 + v^2 = 1) :
    root s ^2 ≤ quadratic s u v := by
  have ht := shear_factor s u v
  rw [h,mul_one] at ht
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((mul_nonneg (abs_nonneg _) (sq_nonneg _)).trans ht.ge) (root_pos _))

theorem shear_minimum (s : ℝ) :
    ∃ u v, u^2+v^2 = 1 ∧ quadratic s u v = root s ^2 := by
  let v := Real.sqrt (1 + root s ^2)⁻¹
  let u := -(side s * root s * v)
  have he : v^2 = (1 + root s ^2)⁻¹ := Real.sq_sqrt (by positivity)
  have hn : u^2+v^2 = 1 := by
    rw [show u = -(side s * root s * v) from rfl,neg_sq,mul_pow,mul_pow,side_sq,he]
    field_simp
    ring
  refine ⟨u,v,hn,?_⟩
  have ht := shear_factor s u v
  rw [hn,mul_one,show u + side s * root s * v = 0 from neg_add_cancel _,
    zero_pow (by decide : 2 ≠ 0),mul_zero] at ht
  exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (root_pos _).ne')

end Squeezing.DiffuseSpin
