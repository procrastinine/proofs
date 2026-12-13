import Kpz.Profile.ScatterOpticalSquare

/-!
# The optimized smooth current inequality at zero momentum

For fixed width and rapidity, subtract the two unit terms in the
squared overlap inequality before taking the momentum to zero.
Keeping the full squared norm improves the row cost by a term
quadratic in the charge carried by the auxiliary representation.
-/

noncomputable section
open Matrix Real MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction ENNReal

namespace Kpz.Profile.Optical
open Kpz.Fibre Kpz.Rows Kpz.Setting Kpz.Transport Kpz.ZeroMomentum

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

lemma smooth_continuous {h : ℝ} (hh : 0 < h) : Continuous (smoothInv h) := by
  unfold smoothInv
  exact (continuous_const.add (Real.continuous_sqrt.comp
    (continuous_const.add (continuous_id.pow 2)))).inv₀
      (fun x => show h+Real.sqrt (h^2+x^2) ≠ 0 by positivity)

lemma smooth_bound {h : ℝ} (hh : 0 < h) (x : ℝ) : ‖smoothInv h x‖ ≤ h⁻¹ := by
  rw [smoothInv,Real.norm_of_nonneg (by positivity)]
  exact inv_anti₀ hh (le_add_of_nonneg_right (Real.sqrt_nonneg _))

lemma smooth_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] {h : ℝ} (hh : 0 < h) :
    Integrable (smoothInv h) μ :=
  Integrable.of_bound (smooth_continuous hh).aestronglyMeasurable _ (ae_of_all _ (smooth_bound hh))

lemma smooth_current_continuous (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    {h : ℝ} (hh : 0 < h) : Continuous fun k => smoothCurrent (Ik q k) h :=
  continuous_integral_Ik hH h0 ht (BoundedContinuousFunction.ofNormedAddCommGroup
    (smoothInv h) (smooth_continuous hh) _ (smooth_bound hh))

private lemma rationalize {h : ℝ} (hh : 0 < h) (ω : ℝ) :
    Real.sqrt (1+(h⁻¹)^2*ω^2) = 1 + h⁻¹*(ω^2*smoothInv h ω) := by
  have hs : Real.sqrt (1+(h⁻¹)^2*ω^2) = Real.sqrt (h^2+ω^2)/h := by
    rw [show 1+(h⁻¹)^2*ω^2 = (h^2+ω^2)/h^2 by field_simp,
      Real.sqrt_div (by positivity),Real.sqrt_sq hh.le]
  rw [hs,smoothInv]
  have he := Real.sq_sqrt (show 0 ≤ h^2+ω^2 by positivity)
  field_simp
  linarith

theorem smooth_ward (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    {h : ℝ} (hh : 0 < h) (k : ℝ) :
    (∫ ω, Real.sqrt (1+(h⁻¹)^2*ω^2) ∂Sk q k) =
      1+Dk k^2*(h⁻¹*smoothCurrent (Ik q k) h) := by
  have := (swapBond d).Sk_prob hH h0 ht k
  have hw := Sk_ward hH h0 ht k
  have hs := integrable_sq_of_ward (Ik_univ hH h0 ht k) hw
  have hi : Integrable (fun ω => ω^2*smoothInv h ω) (Sk q k) := by
    refine (hs.mul_const h⁻¹).mono' ?_ (ae_of_all _ fun ω => ?_)
    · exact hs.aestronglyMeasurable.mul (smooth_continuous hh).aestronglyMeasurable
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (smooth_bound hh _) (sq_nonneg _)
  have hj : (∫ ω, smoothInv h ω ∂((Sk q k).withDensity (fun x => ENNReal.ofReal (x^2)))) =
      ∫ ω, ω^2*smoothInv h ω ∂Sk q k := by
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
    simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
  rw [hw,integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (sq_nonneg _)] at hj
  simp_rw [rationalize hh]
  rw [integral_add (integrable_const _) (hi.const_mul _),integral_const,probReal_univ,one_smul,
    integral_const_mul,←hj,smoothCurrent]
  ring

private lemma remove_zero {A B R : ℝ} {J : ℝ → ℝ} (hc : Continuous J)
    (he : ∀ k : ℝ, (1+A*Dk k^2)^2+B*(B-(1+A*Dk k^2))*Dk k^2 ≤
      (1+R*Dk k^2)*(1+Dk k^2*J k)^2) :
    2*A + B*(B-1) ≤ R+2*J 0 := by
  have hk : Tendsto J (𝓝[≠] 0) (𝓝 (J 0)) := hc.continuousAt.continuousWithinAt
  have hx := Dk_tendsto_zero.pow 2
  have hu : ∀ᶠ k in 𝓝[≠] (0:ℝ),
      2*A+A^2*Dk k^2+B*(B-(1+A*Dk k^2)) ≤
        R+(1+R*Dk k^2)*(2*J k + Dk k^2*(J k)^2) := by
    filter_upwards [eventually_Dk_pos] with k hk
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hk)
    linear_combination he k
  have hL := ((hx.const_mul (A^2)).const_add (2*A)).add
    ((((hx.const_mul A).const_add 1).const_sub B).const_mul B)
  have hR := (((hx.const_mul R).const_add 1).mul
    ((hk.const_mul 2).add (hx.mul (hk.pow 2)))).const_add R
  simpa using le_of_tendsto_of_tendsto hL hR hu

/-- At zero momentum the full overlap gives a gain of
h times the square of the row variance divided by two. -/
theorem optimized_rectangle (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    {a s : ℕ} (ha₁ : 1 ≤ a) (ha : a ≤ d) (hs : 1 ≤ s) (u : ℝ) {h : ℝ} (hh : 0 < h) :
    2*u*rowVariance d a s/rowDenom a s u - h*rowVariance d a s*(rowDenom a s u-(1+rowVariance d a s)/2) ≤
      smoothCurrent (Ik q 0) h := by
  have hW : 0 < rowDenom a s u := zero_lt_one.trans_le (rowDenom_ge ha₁ hs u)
  have he := remove_zero (J := fun k => h⁻¹*smoothCurrent (Ik q k) h) (A := 2*h⁻¹*u*rowVariance d a s/rowDenom a s u)
    (B := rowDenom a s u-rowVariance d a s) (R := rowDenom a s u*(rowDenom a s u-1))
    (continuous_const.mul (smooth_current_continuous hH h0 ht hh))
    (fun k => by rw [←smooth_ward hH h0 ht hh k]; exact square_rectangular_overlaps hd hH h0 ht ha₁ ha hs u h⁻¹ k)
  field_simp at he ⊢
  linarith

theorem optimized_row (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    {s : ℕ} (hs : 1 ≤ s) (u : ℝ) {h : ℝ} (hh : 0 < h) :
    2*u*gam d s/Wu s u - h*gam d s*(Wu s u-(1+gam d s)/2) ≤
      smoothCurrent (Ik q 0) h := by
  simpa only [rowDenom_one,rowVariance_one hd] using
    optimized_rectangle hd hH h0 ht le_rfl (show 1 ≤ d by omega) hs u hh

end Kpz.Profile.Optical
