import Kpz.Profile.WaveUniformAngularInput
import Kpz.Profile.WaveSquareAnchor

/-!
# Analyticity of the two finite rails

The smallness of the widths controls each logarithmic branch on
the full disk. Compactness of the space of projection directions
then provides a common bound for a fixed finite rectangle.
-/

noncomputable section

open Matrix Filter Metric Set MeasureTheory Kpz.Profile.Scatter
open scoped Topology Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {R : ℝ} {a : RowLabel} {z : ℂ}

lemma Small.regular_at (h : Small R a) (hz : ‖z‖ ≤ 1) :
    DifferentiableAt ℂ (Argument.rational R a h).value z := by
  have hd : DifferentiableAt ℂ (halfShift R a) z := by
    have hi := (hasDerivAt_id' z).differentiableAt
    refine ((hi.const_mul (Complex.I*R*a.r)).div
      ((hi.const_mul ((a.v*R:ℝ):ℂ)).const_add 1) ?_).div_const 2
    exact norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans_le (h.den hz))
  have hs (y : ℂ) (hy : ‖y‖ ≤ 1/2) : 1 + y ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    rw [Complex.add_re,Complex.one_re]
    linarith only [(abs_le.mp ((Complex.abs_re_le_norm _).trans hy)).1]
  have hb := (h.bound hz).trans h.2
  exact ((hd.const_add 1).clog (hs _ hb)).sub
    ((hd.neg.const_add 1).clog (hs _ (by rw [Pi.neg_apply,norm_neg]; exact hb)))

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
