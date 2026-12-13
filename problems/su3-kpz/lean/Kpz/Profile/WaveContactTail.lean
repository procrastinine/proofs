module

public import Kpz.Profile.WaveContactBulk

/-!
# Angular errors from local chord estimates

The error of the sine approximation across a split consists of
the two separate errors and a product of chord lengths. In this
form the cost of the initial argument is paid only once, even
when the second interval reaches very close to the edge.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Finset
open scoped Topology

namespace Kpz.Profile.Cut.Angle

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {K T b : ℝ} {H : Ω → ℝ → ℝ}


open Real

variable {L δ : ℝ}

lemma chord_le_square (x : ℝ) : ‖unit x-1‖^2 ≤ x^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_one,
    Complex.normSq_eq_norm_sq,norm_unit,map_one,mul_one,unit,Complex.exp_ofReal_mul_I_re]
  linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

lemma defect_le_square (x : ℝ) : |defect x| ≤ x^2 := by
  rw [← sq_abs x]
  rcases le_total |x| 2 with hx|hx
  · refine (Real.abs_sub_sin_le x).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg |x|)]
  exact (abs_sub _ _).trans (by nlinarith [Real.abs_sin_le_one x])

lemma penalty_split (x y : ℝ) :
    1-cos x ≤ y^2 + ‖unit x-unit y‖^2 := by
  have h : 2*(1-cos x) = ‖unit x-1‖^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_one,
      Complex.normSq_eq_norm_sq,norm_unit,map_one,mul_one,unit,Complex.exp_ofReal_mul_I_re]
    ring
  have hs : ‖unit x-1‖ ≤ ‖unit x-unit y‖ + ‖unit y-1‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hs 2,
    sq_nonneg (‖unit x-unit y‖-‖unit y-1‖),chord_le_square y]

lemma defect_split (x y : ℝ) :
    |defect x| ≤ |defect (x-y)| + 3/2 * y^2 + 1/2 * ‖unit x-unit y‖^2 := by
  have h : defect x = defect (x-y)+defect y - ((unit y - 1) * (unit (x-y) - 1)).im := by
    rw [sub_mul,mul_sub,← unit_add,add_sub_cancel,mul_one,one_mul]
    simp only [Complex.sub_im,unit_im,Complex.one_im,defect]
    ring
  conv_lhs => rw [h]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) (Complex.abs_im_le_norm _)).trans ?_)
  rw [norm_mul,chord]
  nlinarith [sq_nonneg (‖unit y-1‖-‖unit x-unit y‖),chord_le_square y,defect_le_square y]

theorem LocalChord.bound (h : LocalChord μ H K L δ)
    (hK : 0 ≤ K) (hL : 1 ≤ L) (hd : 0 < δ) (hT : 0 ≤ T) (hT' : T < 1)
    (hm : ∀ t : ℝ, Measurable (fun w => H w t))
    (hc : ∀ w, ContinuousOn (H w) (Icc 0 T)) (h0 : ∀ w, H w 0 = 0) :
    Integrable (fun w => defect (H w T)) μ ∧
      (∫ w, 1-cos (H w T) ∂μ) ≤ 13/2*K*(L+log δ^2/12) ∧
      (∫ w, |defect (H w T)| ∂μ) ≤ 31/4*K*(L+log δ^2/12)+6*K*(-log (1-T)) := by
  let b := min T (1-min δ (1/(2*√L)))
  have hr : 1 ≤ √L := one_le_sqrt.mpr hL
  have hp : 0 < L := by linarith
  have hr' : 1/(2*√L) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hb : 0 ≤ b := le_min hT (sub_nonneg.mpr ((min_le_right _ _).trans hr'))
  have hb' : b ≤ T := min_le_left _ _
  obtain ⟨hA,ha⟩ := h.bulk_square hK hL hd hb (min_le_right _ _) (hm b)
    (fun w => (hc w).mono (Icc_subset_Icc_right hb')) h0
  have he : IntervalControl μ H (2*K) b T := h.tail hK hL hT'
  have hK' : 0 ≤ 2*K := by positivity
  obtain ⟨hB,hb''⟩ := he.endpoint hK' hb' hT'
  obtain ⟨hC,hc'⟩ := he.bound hK' hb hb' hT' hm hc
  have hl : 0 < 1-b := by linarith
  have hh : log (1-b) ≤ 0 := log_nonpos hl.le (by linarith)
  have hk : K ≤ K*(L+log δ^2/12) := le_mul_of_one_le_right hK (by linarith [sq_nonneg (log δ)])
  have hm' := (hm T).sub (hm T).sin
  have hx : Integrable (fun w => defect (H w T)) μ :=
    ((hC.abs.add (hA.const_mul (3/2))).add (hB.const_mul (1/2))).mono'
      hm'.aestronglyMeasurable (.of_forall fun w => by
        rw [Real.norm_eq_abs]
        exact defect_split _ _)
  refine ⟨hx,?_,?_⟩
  · have hi : Integrable (fun w => 1-cos (H w T)) μ := (hA.add hB).mono'
      (measurable_const.sub (hm T).cos).aestronglyMeasurable (.of_forall fun w => by
        rw [Real.norm_of_nonneg (sub_nonneg.mpr (cos_le_one _))]
        exact penalty_split _ _)
    refine (integral_mono hi (hA.add hB) (fun w => penalty_split _ _)).trans ?_
    rw [integral_add' hA hB]
    linarith
  refine (integral_mono hx.abs ((hC.abs.add (hA.const_mul (3/2))).add
    (hB.const_mul (1/2))) (fun w => defect_split _ _)).trans ?_
  rw [integral_add' (hC.abs.add (hA.const_mul (3/2))) (hB.const_mul (1/2)),
    integral_add' hC.abs (hA.const_mul (3/2)), integral_const_mul,integral_const_mul]
  change ∫ w, |defect (H w T-H w b)| ∂μ ≤ 3*(2*K)*(log (1-b)-log (1-T)) at hc'
  linarith [mul_nonpos_of_nonneg_of_nonpos hK hh]

end Kpz.Profile.Cut.Angle
