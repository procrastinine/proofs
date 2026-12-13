module

public import Quench.Potts.Rectangles.ObliqueStar

/-!
# The extensive contribution on the tilted central line is even
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n m : ℕ} {l : ℝ}
  {P : Bulk l} (D : Calibrated C P) (Ω : Vacuum (finRotate n) C) {z : ℂ}

variable {a b t u : ℝ}

open Spatial

variable {i j : ℕ}

variable (L : RowLine C (finRotate n)) (S : RowSpectrum C n) {w A : ℝ}

open Cubic Interpolation

namespace Calibrated
include D

theorem vacuum_oblique (w : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      0 < ‖(ringVacuum C n).line.bare P (obliquePoint w)‖^2 ∧
      |log (‖(ringVacuum C n).line.bare P (obliquePoint w)‖^2) +
        cosh (π*w)*(ringVacuum C n).line.rate P| ≤ bound |w| * (1/(n:ℝ))^3 := by
  filter_upwards [eventually_gt_atTop 0,(small_inverse 1).eventually
    (gt_mem_nhds (radius_pos |w|))] with n hn hu
  let Ω := ringVacuum C n
  have hs := D.low_level Ω.line Ω hn le_rfl (Or.inl
    (by rw [RowLine.gap_self];positivity : Ω.line.gap Ω l ≤ 1/(n:ℝ)))
  simpa only [RowLine.tiltedRate,RowLine.vacuum_momentum,mul_zero,add_zero] using
    D.oblique_error Ω.line hn (by positivity) hu.le hs

theorem pressure_even (w : ℝ) :
    (P.φ (obliquePoint (-w))).re = (P.φ (obliquePoint w)).re := by
  let x := (P.φ (obliquePoint (-w))).re - (P.φ (obliquePoint w)).re
  have ht : Tendsto (fun n : ℕ => bound |w| * (1/(n:ℝ))^3) atTop (𝓝 0) := by
    simpa using ((small_inverse 1).pow 3).const_mul (bound |w|)
  suffices |x| ≤ 0 by exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
  refine ge_of_tendsto ht ?_
  filter_upwards [D.vacuum_oblique w,D.vacuum_oblique (-w),eventually_gt_atTop 0] with n h h' hn
  let Ω := ringVacuum C n
  have hp : ‖Ω.line.entireValue l (obliquePoint w)‖ ≠ 0 := by
    intro hz
    have hu := h.1
    rw [RowLine.bare,norm_mul,hz,zero_mul] at hu
    simp at hu
  have hh (z : ℂ) (hz : ‖Ω.line.entireValue l z‖ ≠ 0) :
      log (‖Ω.line.bare P z‖^2) =
        2 * (log ‖Ω.line.entireValue l z‖ - n*(P.φ z).re) := by
    rw [RowLine.bare,norm_mul,Complex.norm_exp,log_pow,log_mul hz (exp_pos _).ne',log_exp]
    simp [sub_eq_add_neg]
  have hh' : ‖Ω.line.entireValue l (obliquePoint (-w))‖ =
      ‖Ω.line.entireValue l (obliquePoint w)‖ := by
    rw [oblique_neg,Ω.entire_star,norm_star]
  have h₁ := h.2
  have h₂ := h'.2
  rw [hh _ hp] at h₁
  rw [hh _ (hh' ▸ hp),hh',abs_neg,mul_neg,cosh_neg] at h₂
  have hh₀ : |x| ≤ n * |x| := le_mul_of_one_le_left (abs_nonneg _)
    (by exact_mod_cast hn)
  apply hh₀.trans
  rw [← abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),← abs_mul]
  unfold x
  rw [abs_le,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  constructor <;> linarith [abs_le.mp h₁,abs_le.mp h₂]

theorem rectangle_even (n m : ℕ) (w : ℝ) :
    rectangleTrace C P n m (obliquePoint (-w)) = rectangleTrace C P n m (obliquePoint w) := by
  rw [rectangleTrace,rectangleTrace,D.pressure_even,oblique_neg]
  have he := trace_conjTranspose (barePair C n l (obliquePoint w)^m)
  rw [conjTranspose_pow,barePair_star,← transpose_pow,trace_transpose] at he
  rw [he,norm_star]

end Calibrated

end Quench.Potts
end
