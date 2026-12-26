import Kpz.ThermalPressure.PhaseWord
import Kpz.ThermalPressure.BandRiemann
import Kpz.ThermalPressure.RowObservable

/-!
# Riemann sums of the band

The band is an integral over rows and rapidities of the imaginary parts of
the rows. Its density is supported on finitely many rows and decays in the
rapidity, and the imaginary part of a row varies, in mean, by at most the
slope times the step. Riemann sums over cells of side `Δ` therefore
approximate the band in mean.
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators ENNReal ComplexConjugate
open Kpz.ThermalState.Fusion Set

namespace Kpz.ThermalPressure

namespace BandSum

open Riemann

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {F : RowIndex d → Ω → ℂ → ℂ} {b : RowIndex d × ℝ → ℝ} {M U T B Δ : ℝ} {r : ℕ}

/-- Riemann sum of the band over the rows of the support and the cells covering `[-KΔ, KΔ]`. -/
def sum (F : RowIndex d → Ω → ℂ → ℂ) (b : RowIndex d × ℝ → ℝ) (M Δ : ℝ) (K : ℕ) (w : Ω) : ℝ :=
  ∑ i ∈ rowSupport d M, ∑ k ∈ Finset.range (2*K),
    (∫ u in node Δ K k..node Δ K (k+1), b (i,u)) * (F i w (node Δ K k)).im

lemma slice_integrable (hb : BandBound M U r b) (hm : 2 ≤ M) (hU : 0 ≤ U) (i : RowIndex d) :
    Integrable (fun u => b (i,u)) := by
  have hM : 0 < M := by linarith
  obtain ⟨hc,-⟩ := Kpz.Profile.Cut.cauchy_kernel hM
  refine (hc.const_mul (U / M^(2+r))).mono'
    (hb.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (.of_forall fun u => ?_)
  rw [Real.norm_eq_abs]
  have hx : M ≤ M + |u| := le_add_of_nonneg_right (abs_nonneg _)
  have hx' : 0 < M + |u| := hM.trans_le hx
  refine (hb.decay (i,u)).trans ?_
  change U / (M + |u|)^(4+r) ≤ U / M^(2+r) * (1 / (M + |u|)^2)
  rw [mul_one_div,div_div]
  refine div_le_div_of_nonneg_left hU (by positivity) ?_
  calc M^(2+r) * (M+|u|)^2 ≤ (M+|u|)^(2+r) * (M+|u|)^2 := by gcongr
    _ = (M+|u|)^(4+r) := by rw [← pow_add]; ring_nf

lemma weighted_eq (hb : BandBound M U r b) (hm : 2 ≤ M) (hU : 0 ≤ U) {G : RowIndex d × ℝ → ℝ}
    (hG : Measurable G) (hG₁ : ∀ x, |G x| ≤ 1) :
    (∫ x, b x * G x ∂rowMeasure d) = ∑ i ∈ rowSupport d M, ∫ u, b (i,u) * G (i,u) := by
  have hi : Integrable (fun x => b x * G x) (rowMeasure d) :=
    (hb.mass hm hU).1.norm.mono' (hb.measurable.mul hG).aestronglyMeasurable
      (.of_forall fun x => by
        rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hG₁ x))
  rw [row_integral hi]
  refine (row_sum (by linarith) fun i hi => ?_).tsum_eq
  have hz (u : ℝ) : b (i,u) = 0 := hb.support (i,u) (by simpa [width] using hi)
  simp [hz]

variable [NeZero d]

omit [IsFiniteMeasure μ] [NeZero d] in
lemma im_measurable (h : PhaseEnergy μ (F i) T B) :
    Measurable (Function.uncurry fun w (u : ℝ) => (F i w u).im) :=
  (h.measurable.comp (measurable_fst.prodMk measurable_snd.complex_ofReal)).im

omit [NeZero d] in
lemma im_modulus (h : PhaseEnergy μ (F i) T B) (hT : 0 ≤ T)
    (ha : StripMean μ (fun w => stripPhase (F i w))) {Δ : ℝ} (v u : ℝ) (hvu : v ≤ u)
    (huv : u ≤ v + Δ) :
    ∫⁻ w, ‖(F i w u).im - (F i w v).im‖ₑ ∂μ ≤ ENNReal.ofReal (Δ * PhaseEnergy.slope μ B) := by
  have hpt (w : Ω) : ‖(F i w u).im - (F i w v).im‖ₑ ≤ ‖realPhase (F i) w (v + (u - v)) -
      realPhase (F i) w v‖ₑ := by
    rw [Real.enorm_eq_ofReal_abs,Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [add_sub_cancel,← Complex.sub_im]
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [realPhase_exp (h.phase w) u,realPhase_exp (h.phase w) v]
    exact norm_exp_sub_exp _ _
  have hm₁ := realPhase_measurable (F := F i) ha 1
  simp only [iteratedDeriv_one] at hm₁
  refine (lintegral_mono hpt).trans ?_
  exact Difference.shift_moment (μ := μ) (realPhase (F i))
    (fun w => Frequency.realPhase_one (h.phase w)) hm₁ (x := v) (a := Δ) (by linarith)
    (fun τ _ => realPhase_slope h hT τ) (by linarith) (by linarith)

omit [NeZero d] in
/-- The mean error of the Riemann sum of the band. -/
theorem band_moment (hb : BandBound M U r b) (hm : 2 ≤ M) (hU : 0 ≤ U)
    (hreg : ∀ i, RegularRow μ (F i)) (hE : ∀ i ∈ rowSupport d M, PhaseEnergy μ (F i) T B)
    (hT : 0 ≤ T) (hΔ : 0 ≤ Δ) (K : ℕ) :
    ∫⁻ w, ‖Cut.weighted (rowMeasure d) b (RowSum.angle F) w - sum F b M Δ K w‖ₑ ∂μ ≤
      ENNReal.ofReal (∑ i ∈ rowSupport d M, (μ.real univ *
        (∫ u in (Ioc (-(K*Δ)) (K*Δ))ᶜ, |b (i,u)|) +
        PhaseEnergy.slope μ B * Δ * ∫ u, |b (i,u)|)) := by
  have hang := RowSum.angle_measurable hreg
  have hdec (w : Ω) : Cut.weighted (rowMeasure d) b (RowSum.angle F) w - sum F b M Δ K w =
      ∑ i ∈ rowSupport d M, ((∫ u, b (i,u) * (F i w u).im) - ∑ k ∈ Finset.range (2*K),
        (∫ u in node Δ K k..node Δ K (k+1), b (i,u)) * (F i w (node Δ K k)).im) := by
    have hGw : Measurable (RowSum.angle F w) :=
      hang.comp (f := fun x => (w,x)) (measurable_const.prodMk measurable_id)
    rw [Cut.weighted,weighted_eq hb hm hU hGw (fun x => RowSum.angle_bound hreg w x),sum,
      ← Finset.sum_sub_distrib]
    rfl
  have hmeas (i : RowIndex d) : Measurable fun w => (∫ u, b (i,u) * (F i w u).im) -
      ∑ k ∈ Finset.range (2*K), (∫ u in node Δ K k..node Δ K (k+1), b (i,u)) *
        (F i w (node Δ K k)).im := by
    have hG : Measurable (Function.uncurry fun w (u : ℝ) => (F i w u).im) :=
      hang.comp (f := fun p : Ω × ℝ => (p.1,(i,p.2))) (measurable_fst.prodMk
          (measurable_const.prodMk measurable_snd))
    have h₂ : Measurable fun w => ∑ k ∈ Finset.range (2*K),
        (∫ u in node Δ K k..node Δ K (k+1), b (i,u)) * (F i w (node Δ K k)).im :=
      Finset.measurable_sum _ fun k _ =>
        (hG.comp (f := fun w => (w,node Δ K k)) (measurable_id.prodMk measurable_const)).const_mul _
    have h₁ : Measurable fun w => ∫ u, b (i,u) * (F i w u).im :=
      (((hb.measurable.comp (measurable_const.prodMk measurable_snd)).mul
        hG).stronglyMeasurable.integral_prod_right').measurable
    exact h₁.sub h₂
  have hrow (i : RowIndex d) (hi : i ∈ rowSupport d M) : ∫⁻ w, ‖(∫ u, b (i,u) * (F i w u).im) -
      ∑ k ∈ Finset.range (2*K), (∫ u in node Δ K k..node Δ K (k+1), b (i,u)) *
        (F i w (node Δ K k)).im‖ₑ ∂μ ≤ ENNReal.ofReal (μ.real univ *
        (∫ u in (Ioc (-(K*Δ)) (K*Δ))ᶜ, |b (i,u)|) +
        PhaseEnergy.slope μ B * Δ * ∫ u, |b (i,u)|) := by
    have hEi := hE i hi
    refine cell_moment (fun u => b (i,u)) (slice_integrable hb hm hU i)
      (hb.measurable.comp (measurable_const.prodMk measurable_id)) (fun w u => (F i w u).im)
      (im_measurable hEi) (fun w u => ?_) hΔ hEi.slope_nonneg (fun v u hvu huv => ?_) K
    · exact (Complex.abs_im_le_norm _).trans_eq (PhaseEnergy.real_unit (hEi.phase w) u)
    · rw [mul_comm]
      exact im_modulus hEi hT ((hreg i).lift) v u hvu huv
  calc ∫⁻ w, ‖Cut.weighted (rowMeasure d) b (RowSum.angle F) w - sum F b M Δ K w‖ₑ ∂μ
      ≤ ∫⁻ w, ∑ i ∈ rowSupport d M, ‖(∫ u, b (i,u) * (F i w u).im) - ∑ k ∈ Finset.range (2*K),
          (∫ u in node Δ K k..node Δ K (k+1), b (i,u)) * (F i w (node Δ K k)).im‖ₑ ∂μ :=
        lintegral_mono fun w => by rw [hdec]; exact enorm_sum_le _ _
    _ = ∑ i ∈ rowSupport d M, ∫⁻ w, ‖(∫ u, b (i,u) * (F i w u).im) - ∑ k ∈ Finset.range (2*K),
          (∫ u in node Δ K k..node Δ K (k+1), b (i,u)) * (F i w (node Δ K k)).im‖ₑ ∂μ :=
        lintegral_finsetSum _ fun i _ => (hmeas i).enorm
    _ ≤ ∑ i ∈ rowSupport d M, ENNReal.ofReal (μ.real univ *
          (∫ u in (Ioc (-(K*Δ)) (K*Δ))ᶜ, |b (i,u)|) +
          PhaseEnergy.slope μ B * Δ * ∫ u, |b (i,u)|) := Finset.sum_le_sum hrow
    _ = _ := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i hi => ?_]
        have := (hE i hi).slope_nonneg
        have h₁ : 0 ≤ ∫ u in (Ioc (-(K*Δ)) (K*Δ))ᶜ, |b (i,u)| :=
          setIntegral_nonneg measurableSet_Ioc.compl fun u _ => abs_nonneg _
        have h₂ : 0 ≤ ∫ u, |b (i,u)| := integral_nonneg fun u => abs_nonneg _
        positivity

end BandSum

end Kpz.ThermalPressure
