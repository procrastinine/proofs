import Kpz.Profile.WaveExchangeSteps
import Kpz.Profile.WaveExchangeContent
import Kpz.Profile.ScatterTransport

/-!
# A rough exponential bound for the real exchange
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Filter Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open scoped Matrix.Norms.L2Operator Topology Kronecker ComplexConjugate

namespace Kpz.Profile.Scatter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {d a s t : ℕ}


open Real Kpz.Rows.Gate
open scoped ComplexOrder

namespace Cells

lemma harmonic_size (hs : 2 ≤ s) :
    ∑ r ∈ range s, 1 / ((r:ℝ)+1) ≤ 2 * log (2*(s:ℝ)) := by
  have he : ∑ r ∈ range s, 1 / ((r:ℝ)+1) = (harmonic s:ℝ) := by
    simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    simp only [Nat.cast_add,Nat.cast_one,one_div]
  have hs' : 2 ≤ (s:ℝ) := by exact_mod_cast hs
  rw [he,Real.log_mul (by norm_num) (by positivity)]
  linarith only [Real.log_two_gt_d9,Real.log_le_log (by norm_num : (0:ℝ)<2) hs',
    harmonic_le_one_add_log s]

lemma ratio_bound (hs : 2 ≤ s) (ha : a ≤ d) {x : ℝ} (hx : |x| ≤ 1/2) :
    Cells.block s a (d-a) x / Cells.block s a 0 x ≤
      exp (4*(d:ℝ)^2 * log (2*(s:ℝ))) := by
  have hcell (r i : ℕ) :
      (x+((r+(d-a)+1+i:ℕ):ℝ))/(x+((r+0+1+i:ℕ):ℝ)) ≤ exp (2*d*(1/((r:ℝ)+1))) := by
    have ht : ((d-a:ℕ):ℝ) ≤ d := by exact_mod_cast Nat.sub_le _ _
    push_cast
    have hp : (r:ℝ)+1 ≤ 2*(x + (r+0+1+(i:ℝ))) := by
      linarith [(abs_le.mp hx).1,Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) r]
    have hl : 0 < (r:ℝ)+1 := by positivity
    have hm : 0 < x+((r:ℝ)+0+1+i) := by linarith
    refine le_trans ?_ (Real.add_one_le_exp _)
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) d),
      mul_le_mul_of_nonneg_right ht hl.le]
  have hs' : 2 ≤ (s:ℝ) := by exact_mod_cast hs
  have hl := Real.log_nonneg (show 1 ≤ 2*(s:ℝ) by linarith)
  unfold Cells.block
  rw [← Finset.prod_div_distrib]
  calc
    _ ≤ ∏ r ∈ range s, ∏ _i ∈ range a, exp (2*d*(1/((r:ℝ)+1))) := by
      apply prod_le_prod₀
      · intro r _
        apply div_nonneg <;> apply Finset.prod_nonneg <;> intro i _ <;> push_cast <;>
          linarith [(abs_le.mp hx).1,Nat.cast_nonneg (α := ℝ) r,Nat.cast_nonneg (α := ℝ) i,
            Nat.cast_nonneg (α := ℝ) (d-a)]
      intro r _
      rw [← Finset.prod_div_distrib]
      apply prod_le_prod₀
      · intro i _
        apply div_nonneg <;> push_cast <;> linarith [(abs_le.mp hx).1,
          Nat.cast_nonneg (α := ℝ) r,Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) (d-a)]
      exact fun i _ => hcell r i
    _ ≤ _ := by
      simp only [← Real.exp_sum, Real.exp_le_exp,sum_const,card_range,nsmul_eq_mul,
        ← Finset.mul_sum]
      have ha' : (a:ℝ) ≤ d := by exact_mod_cast ha
      calc
        _ ≤ (d:ℝ)*(2*d*(2*Real.log (2*(s:ℝ)))) := by gcongr; exact harmonic_size hs
        _ = _ := by ring

end Cells

namespace RectangleModule
variable [NeZero d] (R : RectangleModule ι d a s) (ha₀ : 1 ≤ a) (ha : a < d)

lemma strip_size (hs : 2 ≤ s) {x : ℝ} (hx : |x| ≤ 1/2) :
    ‖R.exchangePath ha₀ ha x‖ ≤ exp (8*(d:ℝ)^2 * log (2*(s:ℝ))) := by
  have ht : |x| < 1 := by linarith
  let C := R.exchangePath ha₀ ha x
  let m := (rectangleCard ha.le s:ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr (rectangleCard_pos _ _)
  have trace_eq : (tauA C).re * m ≤ exp (4*(d:ℝ)^2 * log (2*(s:ℝ))) := by
    refine le_trans (le_of_eq ?_) (Cells.ratio_bound hs ha.le hx)
    apply (eq_div_iff (Cells.positive _ _ _ ht).ne').mpr
    have h := congrArg Complex.re (R.strip_trace_card ha₀ ha ht)
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,
      Complex.natCast_im,mul_zero,sub_zero,C,exchangePath,m] using h
  have bound : m ≤ exp (4*(d:ℝ)^2 * log (2*(s:ℝ))) := by
    refine le_trans (le_of_eq ?_) (Cells.ratio_bound (s := s) hs ha.le (x := 0) (by simp))
    apply (eq_div_iff (Cells.positive _ _ _ (by simp)).ne').mpr
    have h := R.strip_trace_card ha₀ ha (x := 0) (by simp)
    rw [Complex.ofReal_zero,R.strip_zero,tauA_one,one_mul] at h
    exact_mod_cast h
  have he : (trace C).re = (tauA C).re * m * m := by
    rw [tauA,Fintype.card_prod,Nat.cast_mul,R.card_eq ha.le]
    simp only [← Complex.ofReal_natCast, ← Complex.ofReal_mul,← Complex.ofReal_inv,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    unfold m at *
    field_simp
  refine (pos_norm_le_trace (R.strip_positive ha₀ ha (x := x) ht).posSemidef).trans ?_
  change (trace C).re ≤ _
  rw [he,show (8:ℝ)*d^2 * log (2*s) = 4*d^2 * log (2*s) + 4*d^2 * log (2*s) by ring,Real.exp_add]
  exact mul_le_mul trace_eq bound hm.le (Real.exp_pos _).le

end RectangleModule


end Kpz.Profile.Scatter
