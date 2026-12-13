module

public import Kpz.Profile.WaveSchurMixedDensity

/-!
# A density for the finite real kernel

The two coordinates at each node have positive weights at consecutive
indices. Dividing these weights by the cell width puts them on the
same scale as the limiting scalar function.
-/

@[expose] public section

noncomputable section

open Set Real Filter MeasureTheory
open scoped Topology

namespace Kpz.Profile.Schur.Mesh

open Axis

variable (M : Mesh)

abbrev V := Axis.V (coeff M.L) M.L (scale coeff M.L)

def gridDensity (x y : ℝ) :=
  M.onGrid (dot (coeff M.L) M.X M.V M.X M.V (x*M.h/2) (y*M.h/2))

lemma grid_integral (x y : ℝ) :
    Integrable (M.gridDensity x y) ∧ (∫ s, M.gridDensity x y s) =
      K (coeff M.L) M.L (scale coeff M.L) (x*M.h/2) (y*M.h/2) :=
  M.onGrid_integral (normal_K Picard.flow M.length_pos.le _ _ _)

lemma grid_diagonal (x : ℝ) : (∫ s, M.gridDensity x x s) = 1 := by
  rw [(M.grid_integral x x).2]
  exact (constant_diagonal Picard.flow M.length_pos.le _ _).trans
    (initial_scale M.L M.length_pos.le)

lemma grid_eq {s : ℝ} (hs : M.s 0 ≤ s) (x y : ℝ) :
    M.gridDensity x y s =
      M.q (M.site s) * (M.X (M.site s) (x*M.h/2)*M.X (M.site s) (y*M.h/2)) +
      M.q (M.site s+1) * (M.V (M.site s) (x*M.h/2)*M.V (M.site s) (y*M.h/2)) := by
  rw [gridDensity,onGrid,ite_eq_left hs,dot,q,q]
  ring

lemma V_eq (i : ℕ) (t : ℝ) : M.V i t = (exp t)⁻¹ * M.Y i t := by
  unfold Y Axis.Y
  exact (inv_mul_cancel_left₀ (exp_pos t).ne' _).symm

lemma grid_nonneg (x y s : ℝ) : 0 ≤ M.gridDensity x y s := by
  by_cases h : M.s 0 ≤ s
  · have hx := M.coords_nonneg (M.site s) (x*M.h/2)
    have hy := M.coords_nonneg (M.site s) (y*M.h/2)
    rw [M.grid_eq h,M.V_eq,M.V_eq]
    exact add_nonneg (mul_nonneg (M.positive _).le (mul_nonneg hx.1 hy.1))
      (mul_nonneg (M.positive _).le (mul_nonneg
        (mul_nonneg (by positivity) hx.2) (mul_nonneg (by positivity) hy.2)))
  simp only [gridDensity,onGrid,h,ite_false,le_refl]

lemma grid_le (x y s : ℝ) :
    M.gridDensity x y s ≤ M.gridDensity x x s + M.gridDensity y y s := by
  by_cases h : M.s 0 ≤ s
  · rw [M.grid_eq h,M.grid_eq h,M.grid_eq h,add_add_add_comm]
    have hb (u v : ℝ) : u*v ≤ u*u+v*v := by
      nlinarith only [sq_nonneg (u-v),sq_nonneg u,sq_nonneg v]
    rw [← mul_add,← mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_left (hb _ _) (M.positive _).le)
      (mul_le_mul_of_nonneg_left (hb _ _) (M.positive _).le)
  simp only [gridDensity,onGrid,h,ite_false,add_zero,le_refl]

end Kpz.Profile.Schur.Mesh
