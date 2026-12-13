import Kpz.Profile.ScatterMatrixRatio
import Kpz.Profile.ScatterStripPolynomial
import Kpz.Profile.ScatterBraidMetric

/-!
# Quantitative pole separation in the analytic strip

A difference in real rapidities keeps all poles away from the
real parameter. At equal rapidities one can still use half the
distance between the first shift and the edge of the strip.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Set

namespace Kpz.Profile.Scatter

def StripSeparation (ε u v x : ℝ) := ε ≤ |u-v| ∨ ε ≤ (1-|x|)/2

lemma StripSeparation.neg {ε u v x : ℝ} (h : StripSeparation ε u v x) :
    StripSeparation ε u v (-x) := by simpa only [StripSeparation,abs_neg] using h

namespace Braid

lemma lower_upper (u x : ℝ) : lower u x = upper u (-x) := by
  rw [lower,upper,Complex.ofReal_neg]
  ring

lemma upper_poly (v r : ℝ) : PolyBound 1 (fun t => upper v (r*t)) := by
  simp only [upper, Complex.ofReal_mul, div_eq_mul_inv]
  exact (PolyBound.const _).add ((PolyBound.parameter.const_mul _).mul_const _)

lemma upper_dist (v r x y : ℝ) (hr : |r| = 1) :
    ‖upper v (r*y) - upper v (r*x)‖ ≤ |y-x| := by
  have h : upper v (r*y) - upper v (r*x) = ((r*(y-x)/2:ℝ):ℂ) := by
    unfold upper
    push_cast
    ring
  rw [h,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_mul,hr,one_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [abs_nonneg (y-x)]

lemma pole_distance {ε u v x y l : ℝ} (h : StripSeparation ε u v x) (hy : |y| < 1)
    (hl : 1 ≤ |l|) : ε ≤ ‖(l:ℂ) + (upper u x - upper v y)‖ := by
  rcases h with h|h
  · refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp [upper]
    convert h using 1
    rw [abs_sub_comm]
    congr 1
    ring
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  simp only [upper,Complex.add_re,Complex.mul_re,Complex.neg_re,Complex.I_re,
    Complex.neg_im,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,
    Complex.div_ofNat_re]
  rw [abs_lt] at hy
  have hx := le_abs_self x
  have hx' := neg_le_abs x
  rcases le_abs.mp hl with hl|hl
  · exact le_trans (by linarith) (le_abs_self _)
  exact le_trans (by linarith) (neg_le_abs _)

end Braid

namespace RectangleModule

open Braid

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {d a s : ℕ} [NeZero d] {ε u v x : ℝ} (R : RectangleModule ι d a s)
  (ha₀ : 1 ≤ a) (ha : a < d)

lemma strip_ratio (he : 0 < ε) (h : StripSeparation ε u v x) (hx : |x| < 1)
    (r : ℝ) (hr : |r| = 1) :
    MatrixRatio (Ioo (-1) 1) ε (stripDegree d s)
      (fun t => R.stripMatrix ha₀ ha (upper u x - upper v (r*t))) := by
  let z := fun t => upper u x - upper v (r*t)
  have ht (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) : |r*t| < 1 := by
    rw [abs_mul,hr,one_mul]
    exact abs_lt.mpr ht
  have hz : PolyBound 1 z := (PolyBound.const _).sub (upper_poly v r)
  have hI : ∀ t ∈ Ioo (-1:ℝ) 1, |(z t).re| < 1 :=
    fun t h' => (near hx (ht t h') u v).ac
  have hD : Denominator (Ioo (-1) 1) ε (poles d s).card
      (fun t => poleProduct (poles d s) (z t)) := by
    apply Denominator.poles _ he hz
    · intro l hl t h'
      exact pole_distance h (ht t h') (poles_gap hl)
    intro b _ c _
    dsimp only [z]
    rw [sub_sub_sub_cancel_left,norm_sub_rev]
    exact upper_dist v r b c hr
  obtain ⟨P,hP,hE⟩ := R.strip_polynomial ha₀ ha hz hI
  exact ⟨_,P,(hD.pow (2*(d*s))).mono (Nat.mul_le_mul_left _ (Nat.le_succ _)),hP,hE⟩

lemma strip_ratio_upper (he : 0 < ε) (h : StripSeparation ε u v x) (hx : |x| < 1) :
    MatrixRatio (Ioo (-1) 1) ε (stripDegree d s)
      (fun t => R.stripMatrix ha₀ ha (upper u x - upper v t)) := by
  simpa only [one_mul] using R.strip_ratio ha₀ ha he h hx 1 abs_one

lemma strip_ratio_lower (he : 0 < ε) (h : StripSeparation ε u v x) (hx : |x| < 1) :
    MatrixRatio (Ioo (-1) 1) ε (stripDegree d s)
      (fun t => R.stripMatrix ha₀ ha (upper u x - lower v t)) := by
  simpa only [neg_one_mul,lower_upper] using R.strip_ratio ha₀ ha he h hx (-1) (by norm_num)

end RectangleModule
end Kpz.Profile.Scatter
