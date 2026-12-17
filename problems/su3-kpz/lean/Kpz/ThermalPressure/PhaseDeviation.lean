import Kpz.ThermalPressure.PhaseGap

/-!
# The angle and its sine near the edges of a thermal strip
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

lemma gap_measurable (hf : Measurable (Function.uncurry F)) (x : ℝ) :
    Measurable (fun a : Ω × ℝ => gap (stripPhase (F a.1)) a.2 x) := by
  have hm := lift_measurable hf
  have hn : Measurable (fun a : Ω × ℝ => (a.1,edge x (-a.2/2))) :=
    measurable_fst.prodMk (by unfold edge;fun_prop)
  have hp : Measurable (fun a : Ω × ℝ => (a.1,edge x (a.2/2))) :=
    measurable_fst.prodMk (by unfold edge;fun_prop)
  exact ((hm.comp hn).add (hm.comp hp)).re.sub
    (measurable_const.mul (hm.comp (measurable_fst.prodMk (measurable_const (a:=(x:ℂ))))).re)

lemma rate_measurable (hf : Measurable (Function.uncurry F)) (x : ℝ) :
    Measurable (fun a : Ω × ℝ => rate (stripPhase (F a.1)) a.2 x) := by
  have hm := measurable_path (f:=fun w => stripPhase (F w)) (lift_measurable hf)
  have hn : Measurable (fun a : Ω × ℝ => (a.1,edge x (-a.2/2))) :=
    measurable_fst.prodMk (by unfold edge;fun_prop)
  have hp : Measurable (fun a : Ω × ℝ => (a.1,edge x (a.2/2))) :=
    measurable_fst.prodMk (by unfold edge;fun_prop)
  exact ((hm.comp hn).im.sub (hm.comp hp).im).div_const 2

/-- The integration is in the full interval measure. Choosing L comparable
to the energy divided by the chord bound keeps the loss logarithmic. -/
theorem deviation (h : PhaseEnergy μ F T B)
    (hT : 0 ≤ T) (hL : 1 ≤ L) (x : ℝ)
    (hk : ∀ t ∈ Ioc (0:ℝ) T, ∫ w, excess (stripPhase (F w)) t x ∂μ ≤ K) :
    Integrable (fun w => Angle.defect (gap (stripPhase (F w)) T x)) μ ∧
    ∫ w, |Angle.defect (gap (stripPhase (F w)) T x)| ∂μ ≤
      8*((log L+2)*K + (2/L)*B) * (-log (1-T)) := by
  have hq := gap_measurable h.measurable x
  have hm := ((measurable_const (a:=(1:ℝ))).sub hq.cos).mul (rate_measurable h.measurable x)
  have hu : Measurable (fun w => gap (stripPhase (F w)) T x) :=
    hq.comp measurable_prodMk_right
  refine integrate_variation hT h.closed
    (g:=fun w t => excess (stripPhase (F w)) t x * rate (stripPhase (F w)) t x)
    hm (hu.sub hu.sin)
    (fun w => excess_integral (h.phase w).lift hT h.closed x) ?_
  intro t ht
  let p (w : Ω) := excess (stripPhase (F w)) t x
  have hp : Measurable p := measurable_const.sub (hq.comp measurable_prodMk_right).cos
  have h₀ (w) : 0 ≤ p w := (excess_bounds _ _ _).1
  have h₂ (w) : p w ≤ 2 := (excess_bounds _ _ _).2
  have ht' : |t| < 1 := (abs_of_pos ht.1).trans_lt (ht.2.trans_lt h.closed)
  have h₁ := h.weighted ht.2 (z:=edge x (-t/2)) (by
    rw [edge_im,abs_div,abs_neg,abs_of_pos ht.1,abs_of_pos (by norm_num : (0:ℝ) < 2)])
    hL hp h₀ h₂ (hk t ht)
  have h₃ := h.weighted ht.2 (z:=edge x (t/2)) (by
    rw [edge_im,abs_div,abs_of_pos ht.1,abs_of_pos (by norm_num : (0:ℝ) < 2)])
    hL hp h₀ h₂ (hk t ht)
  have hi := (h₁.1.add h₃.1).div_const 2
  have hh (w) : |p w * rate (stripPhase (F w)) t x| ≤
      (p w * ‖deriv (stripPhase (F w)) (edge x (-t/2))‖ +
        p w * ‖deriv (stripPhase (F w)) (edge x (t/2))‖)/2 := by
    rw [abs_mul,abs_of_nonneg (h₀ w),←mul_add,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (rate_bound (h.phase w).lift x ht') (h₀ w)
  have hv : Integrable (fun w => |p w * rate (stripPhase (F w)) t x|) μ := by
    apply hi.mono' (continuous_abs.measurable.comp (hm.comp
      (show Measurable (fun w : Ω => (w,t)) from measurable_prodMk_right))).aestronglyMeasurable
    exact .of_forall fun w => (Real.norm_of_nonneg (abs_nonneg _)).trans_le (hh w)
  refine ⟨hv,(integral_mono hv hi hh).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_div,integral_add h₁.1 h₃.1]
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by linarith [h₁.2,h₃.2])

end PhaseEnergy

end Kpz.ThermalPressure
