import Kpz.ThermalPressure.StripAverage
import Kpz.ThermalPressure.PhaseDeviation

/-!
# Analyticity and uniform size of the tested lift on sub-strips
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut
open scoped Topology BigOperators

open Metric Set
open scoped ComplexConjugate

namespace Kpz.ThermalPressure

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {F : Ω → ℂ → ℂ} {t T B K L : ℝ} {z : ℂ}

open Angle


namespace PhaseEnergy

attribute [local irreducible] stripPhase pathDerivative

open Jet.Strip

theorem regular
    (h : ∀ T ∈ Ico (1/2:ℝ) 1, ∃ B, PhaseEnergy μ F T B) :
    StripMean μ (fun w => stripPhase (F w)) := by
  obtain ⟨_,h₀⟩ := h (1/2) (by norm_num)
  refine ⟨fun w => (h₀.phase w).lift,lift_measurable h₀.measurable,fun z hz => ?_⟩
  let t := 2*|z.im|
  let T := (1+t)/2
  have ha : t < 1 := by change |z.im| < 1/2 at hz; unfold t; linarith
  have ht : T ∈ Ico (1/2:ℝ) 1 := by
    have hp : 0 ≤ t := by unfold t;positivity
    exact ⟨by unfold T;linarith,by unfold T;linarith⟩
  obtain ⟨B,hb⟩ := h T ht
  have hs : |z.im| ≤ t/2 := by unfold t;linarith
  refine ⟨radius t,momentCost μ T B * (2*(1+|z.re|)),radius_pos ha,
    disk_strip hs ha, fun y hy => ?_⟩
  obtain ⟨hr,hi⟩ := disk_width (n:=1) le_rfl hs hy
  obtain ⟨hj,hq⟩ := hb.moment ht.1 (z:=y) (by unfold T; linarith)
  exact ⟨hj,hq.trans (mul_le_mul_of_nonneg_left hr (hb.cost_nonneg ht.1))⟩

def testedLift (μ : Measure Ω) (Z : Jet.Test Ω) (F : Ω → ℂ → ℂ) :=
  averageLift μ Z (fun w => stripPhase (F w))

lemma test_norm (h : PhaseEnergy μ F T B) (Z : Jet.Test Ω)
    (hT : 1/2 ≤ T) (hz : |z.im| ≤ T/2) :
    ‖testedLift μ Z F z‖ ≤ momentCost μ T B * (1+|z.re|) := by
  obtain ⟨hi,hb⟩ := h.moment hT hz
  have ht := StripMean.tested_norm (F:=fun w => stripPhase (F w)) (z:=z) Z hi
  exact norm_integral_le_integral_norm _ |>.trans (ht.2.trans hb)

lemma bounds (h : PhaseEnergy μ F T B)
    (hm : StripMean μ (fun w => stripPhase (F w))) (Z : Jet.Test Ω) (hT : 1/2 ≤ T) :
    Bounds (testedLift μ Z F) T (momentCost μ T B) ∧
    LinearTest (fun x : ℝ => (testedLift μ Z F x).re) (momentCost μ T B) ∧
    LinearTest (sides (testedLift μ Z F) T) (2*momentCost μ T B) := by
  have ht := h.closed
  have hv := h.cost_nonneg hT
  have hr := (hm.tested Z).mean
  have hc : Bounds (testedLift μ Z F) T (momentCost μ T B) := by
    refine ⟨by linarith,ht.le,hv,fun z hz => hr z (show |z.im| < 1/2 by linarith),
      fun z hz => (h.test_norm Z hT hz).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (by rw [add_comm];exact add_one_le_exp _) hv
  have hd (x : ℝ) : AnalyticAt ℂ (testedLift μ Z F) x :=
    hc.regular _ (by rw [Complex.ofReal_im,abs_zero];linarith)
  refine ⟨hc,⟨hv,?_,fun x => (Complex.abs_re_le_norm _).trans ?_⟩,
    ⟨by positivity,hc.sides_cont.measurable,fun x => ?_⟩⟩
  · exact (Complex.continuous_re.comp (show Continuous (fun x : ℝ => testedLift μ Z F x) from
      continuous_iff_continuousAt.mpr fun x =>
        (hd x).continuousAt.comp Complex.continuous_ofReal.continuousAt)).measurable
  · simpa using h.test_norm Z hT (z:=x) (by rw [Complex.ofReal_im,abs_zero];linarith)
  · have ha : 0 ≤ T/2 := by linarith
    unfold sides
    refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
    have hn := h.test_norm Z hT (z:=edge x (-T/2))
      (by rw [edge_im,neg_div,abs_neg,abs_of_nonneg ha])
    have hp := h.test_norm Z hT (z:=edge x (T/2)) (by rw [edge_im,abs_of_nonneg ha])
    rw [edge_re] at hn hp
    exact (add_le_add hn hp).trans_eq (by ring)

end PhaseEnergy

end Kpz.ThermalPressure
