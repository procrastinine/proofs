import Kpz.Profile.WaveTodaCorner
import Kpz.Profile.WaveTodaFactorial

/-!
# Mode weights for the line observable

The first-height kernel is normalized by its value at zero.
The formula follows by evaluating the two products in the
interpolation identity for the opposite corner.
-/

noncomputable section

open Matrix Finset Kpz.Profile.Cut.Jet Kpz.Profile.Scatter.Cell

namespace Kpz.Profile.Toda

variable {d : ℕ}

def lineWeight (d l : ℕ) : ℝ :=
  (d:ℝ)/(d-1:ℝ) * ((2*l+1) * ((d-1).factorial:ℝ)^2) /
    (((d-1-l).factorial:ℝ) * (d+l).factorial)

variable [NeZero (d-1)]

theorem line_projection (k : Plane d) :
    (projection k * bridge d) 0 0 / (((d:ℝ)-1)/d) = lineWeight d (height k) := by
  have hd : 2 ≤ d := by have := k.isLt; omega
  have hp : 1 < (d:ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hp' : 0 < (d:ℝ)-1 := by linarith
  have hg := eigenvalue_product k
  change |gaps k| * (2*(k.val:ℝ)+3) * eigen k.val = _ at hg
  rw [show d-1-1-k.val = d-1-height k by unfold height; omega,
    show k.val+2+(d-1) = d+height k by unfold height; omega] at hg
  have hw := congrArg (fun M : Matrix (Plane d) (Plane d) ℝ => M 0 0) (projection_bridge k)
  simp only [Matrix.mul_diagonal,Matrix.smul_apply,smul_eq_mul,weight,height,
    Fin.val_zero,Nat.cast_one,zero_add,one_mul] at hw
  have he := projection_first_product k
  rw [path_product hd] at he
  have hf : ((d-1).factorial:ℝ) = ((d:ℝ)-1) * (d-2).factorial := by
    nth_rw 1 [show d-1 = d-2+1 by omega]
    rw [Nat.factorial_succ,Nat.cast_mul,show d-2+1 = d-1 by omega,Nat.cast_sub (by omega)]
    simp
  have hc := (abs_pos.mpr (gaps_ne_zero k))
  have hu := eigen_pos k.val
  have hi : 0 < (2*(k.val:ℝ)+3) := by positivity
  have hn : 0 < (d:ℝ) := by linarith
  rw [lineWeight,← hg,show 2*(height k:ℝ)+1 = 2*(k.val:ℝ)+3 by unfold height; push_cast; ring]
  field_simp
  linear_combination
    - |gaps k| * hw + ((d:ℝ)-1) * he - ((d-1).factorial:ℝ) * hf

theorem line_modes (h : ℕ → ℝ) :
    kernel d h 0 0 / kernel d (fun _ => 1) 0 0 =
      ∑ k : Plane d, lineWeight d (height k) * h (height k) := by
  have hp : 0 < (d:ℝ) := (dimension_pos (d := d) (by have := NeZero.ne (d-1); omega)).1
  have hf : kernel d (fun _ => 1) 0 0 = ((d:ℝ)-1)/d := by
    rw [kernel_initial d (fun _ => rfl),bridge,Matrix.of_apply,min_self]
    simp only [height,Fin.val_zero,Nat.cast_one,zero_add,one_mul]
    field_simp
  rw [hf,kernel_expansion,Matrix.sum_apply,Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_apply,smul_eq_mul,← line_projection k]
  ring

end Kpz.Profile.Toda
