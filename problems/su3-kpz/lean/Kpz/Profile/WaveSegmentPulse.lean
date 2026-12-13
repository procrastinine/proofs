import Kpz.Profile.WaveSegmentLinear
import Kpz.Profile.WaveSegmentLeading

/-!
# Integration of a single spectral variation
-/

noncomputable section

open MeasureTheory Filter Matrix Real
open scoped ENNReal Topology Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical

open Square Square.Disk Square.Disk.Table Square.Resampling

namespace Replacement

variable {n : ℕ} {e : Bool} {A B : Table n} {w z : ℂ}


variable {C H I X Y Z : Edge n} {A₀ : Table n} {p : Span n} {M r L : ℝ}

open Metric

variable {R : ℝ} {c : ℂ}

lemma rail_continuous (e : Bool) (C : Edge n) : Continuous (rail e C) := by
  have hc : Continuous (value C) := value_continuous.comp (continuous_const.prodMk continuous_id)
  cases e
  · exact hc.comp (continuous_const.sub continuous_id)
  exact (hc.comp (Complex.continuous_conj.comp (continuous_const.add continuous_id))).matrix_conjTranspose

lemma Fits.remainder_continuous (h : Fits e p C A) (hr : 0 < R) :
    ContinuousOn (remainder e p C A) (sphere 0 R) ∧
    ContinuousOn (fun z => (remainder e p C A z)⁻¹) (sphere 0 R) := by
  have ht : ContinuousOn (remainder e p C A) (sphere 0 R) := by
    intro z hz
    have hi := continuousAt_id.inv₀ (Contour.radius_ne hr hz)
    have hs : Continuous (onEdge A (!e) true) := rail_continuous _ _
    exact ((hs.continuousAt.comp hi).mul (rail_continuous e (appendEdge e p.1 C)).continuousAt
      ).continuousWithinAt
  refine ⟨ht,?_⟩
  intro z hz
  have hm : ContinuousAt Ring.inverse (remainder e p C A z).det := by
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext fun _ => Ring.inverse_eq_inv _]
    exact continuousAt_inv₀ (h.remainder_unit _).ne_zero
  exact (continuousAt_matrix_inv _ hm).comp_continuousWithinAt (ht _ hz)

lemma trace_continuous : Continuous (fun U : Operator n => normalized U) :=
  continuous_const.mul continuous_id.matrix_trace

def pulse (c : ℂ) (U : Operator n) (V : ℂ → Operator n) (X : Edge n) (z : ℂ) :=
  (1+c)*Contour.kernel c z * insertion U (V z) X

lemma Fits.pulse_int (h : Fits e p C A) (hc : ‖c‖ < R) (U : Operator n) (X : Edge n) :
    CircleIntegrable (pulse c U (remainder e p C A) X) 0 R := by
  have hr := (norm_nonneg _).trans_lt hc
  obtain ⟨hu,hv⟩ := h.remainder_continuous hr
  have hh : ContinuousOn (fun z => U * remainder e p C A z * jet X *
      (remainder e p C A z)⁻¹) (sphere 0 R) :=
    ((continuousOn_const.mul hu).mul continuousOn_const).mul hv
  exact ((continuousOn_const.mul (Contour.kernel_continuous hc)).mul
    (trace_continuous.comp_continuousOn hh)).circleIntegrable hr.le

lemma Fits.density_int (h : Fits e p C A) (g : Fits e p H B) (hR : 1 < R)
    (hc : ‖c‖ < R) (U : Operator n) :
    CircleIntegrable (fun z => Contour.subtraction c z * density e p C H A B U z) 0 R := by
  have hr := (norm_nonneg _).trans_lt hc
  have hb : ‖(-1:ℂ)‖ < R := by simpa
  have hd := ((wrap_hol h.factor g.factor e U).continuous.continuousOn (s:=sphere 0 R)).sub
    (Contour.outside_continuous (wrap_hol h.factor g.factor (!e) U) hr)
  have ha : ContinuousOn (density e p C H A B U) (sphere 0 R) :=
    hd.congr fun z hz => (h.wrap_sub g U (Contour.radius_ne hr hz)).symm
  exact (((Contour.kernel_continuous hc).sub (Contour.kernel_continuous hb)).mul ha
    ).circleIntegrable hr.le

lemma avg_estimate {f g h : ℂ → ℂ} (hf : CircleIntegrable f 0 R)
    (hg : CircleIntegrable g 0 R) (hh : CircleIntegrable h 0 R) (hr : 0 < R)
    (hl : 0 ≤ r) (he : ∀ z, ‖z‖ = R → ‖f z - (r:ℂ)*(g z-h z)‖ ≤ M) :
    ‖circleAverage f 0 R‖ ≤ r*(‖circleAverage g 0 R‖+‖circleAverage h 0 R‖) + M := by
  have hi : CircleIntegrable (fun z => (r:ℂ) • (g z-h z)) 0 R := (hg.sub hh).const_smul (a:=(r:ℂ))
  have hm : ‖circleAverage f 0 R - (r:ℂ) • (circleAverage g 0 R-circleAverage h 0 R)‖ ≤ M := by
    rw [← circleAverage_fun_sub hg hh,← circleAverage_fun_smul,← circleAverage_fun_sub hf hi]
    apply norm_circleAverage_le_circleAverage_norm.trans
    refine circleAverage_mono_on_of_le_circle (hf.sub hi).norm ?_
    intro z hz
    rw [abs_of_pos hr,mem_sphere_zero_iff_norm] at hz
    exact he z hz
  apply (norm_le_norm_sub_add _ _).trans
  rw [add_comm]
  refine add_le_add ?_ hm
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hl]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) hl

end Replacement

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical
