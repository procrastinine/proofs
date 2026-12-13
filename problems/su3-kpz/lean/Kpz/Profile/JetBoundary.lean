import Kpz.Profile.JetCauchy

/-!
# The point source of the strip walk

The Cauchy law of width b is obtained by dilation of the law of width
one. As b tends to zero it therefore acts like a point mass on the
bounded continuous function giving the strip density.
-/
noncomputable section

open Real Filter Set MeasureTheory

namespace Kpz.Profile.Cut.Jet
open Scatter.Cell

open scoped Topology

namespace Cauchy

variable {b u v : ℝ}


lemma strip_cont : Continuous strip :=
  (continuous_const.mul (Real.continuous_cosh.comp
    (continuous_const.mul continuous_id'))).inv₀
    (fun x => (mul_pos (by norm_num : (0:ℝ)<2) (Real.cosh_pos (π*x))).ne')

lemma strip_le_one (x : ℝ) : |strip x| ≤ 1 := by
  rw [abs_of_pos (strip_pos _)]
  exact (strip_le x).trans (div_le_self (by norm_num) (by nlinarith [abs_nonneg x]))

lemma scale (hb : 0 < b) (x : ℝ) : law b (b*x) = b⁻¹ * law 1 x := by
  have h : denominator b (b*x) = b^2 * denominator 1 x := by unfold denominator; ring
  rw [law,law,h]
  field_simp

lemma change (hb : 0 < b) (u : ℝ) :
    extend (law b) u = ∫ x, strip (u-b*x) * law 1 x := by
  have hi := Measure.integral_comp_mul_left (fun x => strip (u-x) * law b x) b
  simp only [scale hb,smul_eq_mul,abs_of_pos (inv_pos.mpr hb)] at hi
  simp_rw [mul_left_comm _ (b⁻¹),integral_const_mul] at hi
  exact (mul_left_cancel₀ (inv_ne_zero hb.ne') hi).symm

def smooth (u b : ℝ) := ∫ x, strip (u-b*x) * law 1 x

lemma smooth_cont (u : ℝ) : Continuous (smooth u) := by
  have hb : (0:ℝ)<1 := by norm_num
  apply continuous_iff_continuousAt.mpr
  intro b
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun b x => strip (u-b*x) * law 1 x)
    (f := fun x => strip (u-b*x) * law 1 x)
    (law 1) (.of_forall fun a => ?_) (.of_forall fun a => .of_forall fun x => ?_)
    (size hb).1 (.of_forall fun x => ?_)
  · exact ((strip_cont.comp (continuous_const.sub
      (continuous_const.mul continuous_id'))).mul (law_continuous hb)).aestronglyMeasurable
  · rw [Real.norm_eq_abs,abs_mul,abs_of_pos (law_pos hb _)]
    exact mul_le_of_le_one_left (law_pos hb _).le (strip_le_one _)
  · exact ((strip_cont.comp (continuous_const.sub
      (continuous_id'.mul continuous_const))).mul continuous_const).continuousAt

lemma smooth_zero (u : ℝ) : smooth u 0 = strip u := by
  simp [smooth,integral_const_mul,(size (show (0:ℝ)<1 by norm_num)).2]

theorem first (u : ℝ) : law 1 u = extend (law 2) u + strip u := by
  have ht : ContinuousWithinAt (fun b => law b u - (smooth u (b+1) + smooth u (b-1)))
      (Ioi (1:ℝ)) 1 := by
    have hh : ContinuousAt (fun b => law b u) 1 := by
      unfold law denominator
      exact (continuousAt_id.div_const _).div
        (continuousAt_const.mul (continuousAt_const.add ((continuousAt_id.pow 2).div_const _)))
        (mul_ne_zero Real.pi_ne_zero (denominator_pos (by norm_num) u).ne')
    exact (hh.sub (((smooth_cont u).comp (continuous_id'.add continuous_const)).continuousAt.add
      ((smooth_cont u).comp (continuous_id'.sub continuous_const)).continuousAt)).continuousWithinAt
  have he := tendsto_nhds_unique ht (tendsto_const_nhds (x := (0:ℝ)) |>.congr' (by
    filter_upwards [self_mem_nhdsWithin] with b hb
    change 1 < b at hb
    rw [recover hb,change (by linarith : 0 < b+1),change (by linarith : 0 < b-1)]
    simp [smooth]))
  rw [change (show (0:ℝ) < 2 by norm_num)]
  dsimp only at he
  rw [sub_self,smooth_zero,show (1:ℝ)+1=2 by norm_num,sub_eq_zero] at he
  exact he

end Cauchy
end Kpz.Profile.Cut.Jet
