module

public import Mathlib.MeasureTheory.Measure.IntegralCharFun
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# From characteristic functions to tight transfer laws

Average the characteristic-function deficit over a small symmetric
interval of angles. The resulting integral is real and nonnegative.
It bounds the probability of large transfers for arbitrary probability
measures on the real line, without a moment assumption.
-/

@[expose] public section

noncomputable section

namespace Mbl.Counting.Escape

open MeasureTheory Filter
open scoped Topology ENNReal

variable {ι : Type*} {ν : ι → Measure ℝ} {μ : Measure ℝ} {h : ℝ}

/-- Uniform continuity at zero of the real parts, over an arbitrary
family of transfer laws. -/
def AngleContinuous (ν : ι → Measure ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ a in 𝓝 (0 : ℝ), ∀ t, 1 - (charFun (ν t) a).re < ε

variable [IsProbabilityMeasure μ]

theorem deficit_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) :
    0 ≤ 1 - (charFun μ a).re :=
  sub_nonneg.mpr ((Complex.re_le_norm _).trans (norm_charFun_le_one _))

theorem deficit_continuous (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Continuous (fun a : ℝ => 1 - (charFun μ a).re) :=
  continuous_const.sub (Complex.continuous_re.comp continuous_charFun)

/-- The real part suffices because integrating symmetrically cancels
the imaginary part of the characteristic function. -/
theorem tail_le_angle (μ : Measure ℝ) [IsProbabilityMeasure μ] (hh : 0 < h) :
    μ.real {x | 2/h < |x|} ≤ h⁻¹ * ∫ a in -h..h, 1 - (charFun μ a).re := by
  have ht := measureReal_abs_gt_le_integral_charFun (μ := μ)
    (show 0 < 2/h by positivity)
  rw [show -2 * (2/h)⁻¹ = -h by field_simp,
    show 2 * (2/h)⁻¹ = h by field_simp,
    show (2:ℝ)⁻¹*(2/h) = h⁻¹ by field_simp] at ht
  let z : ℂ := ∫ t in -h..h, 1 - charFun μ t
  have hi : z.im = 0 := by
    unfold z
    rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegrable_charFun,
      intervalIntegral.integral_const,integral_charFun_Icc hh]
    simp
  have hr : (∫ t in -h..h, 1 - (charFun μ t).re) = z.re := by
    have he := Complex.reCLM.intervalIntegral_comp_comm
      (f := fun t => 1 - charFun μ t)
      (a := -h) (b := h) (intervalIntegrable_const.sub intervalIntegrable_charFun)
    simpa only [Complex.reCLM_apply,Complex.sub_re,Complex.one_re,z] using he
  have hn : 0 ≤ z.re := by
    rw [← hr]
    exact intervalIntegral.integral_nonneg (by linarith) fun a _ => deficit_nonneg μ a
  have hz := Complex.re_add_im z
  rw [hi,Complex.ofReal_zero,zero_mul,add_zero] at hz
  have hnorm : ‖z‖ = z.re := by
    calc
      _ = ‖(z.re : ℂ)‖ := congrArg norm hz.symm
      _ = _ := Complex.norm_of_nonneg hn
  exact ht.trans_eq (congrArg (h⁻¹ * ·) (hnorm.trans hr.symm))

/-- A uniform bound δ on the deficit for |a| ≤ h costs at most 2δ
in the probability beyond radius 2/h. -/
theorem tail_le_twice (hh : 0 < h) {δ : ℝ}
    (hd : ∀ a ∈ Set.Icc (-h) h, 1 - (charFun μ a).re ≤ δ) :
    μ.real {x | 2/h < |x|} ≤ 2*δ := by
  have he := intervalIntegral.integral_mono_on (μ := volume)
    (show -h ≤ h by linarith) ((deficit_continuous μ).intervalIntegrable _ _)
    intervalIntegrable_const hd
  rw [intervalIntegral.integral_const,smul_eq_mul] at he
  refine (tail_le_angle μ hh).trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_)
  field_simp
  ring

variable [∀ t, IsProbabilityMeasure (ν t)]

theorem tail_of_angle (hc : AngleContinuous ν) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ t, (ν t).real {x | R < |x|} < ε := by
  intro ε hε
  obtain ⟨r,hr,hdef⟩ := Metric.eventually_nhds_iff.mp (hc (ε/4) (by positivity))
  refine ⟨2/(r/2),by positivity,fun t => ?_⟩
  refine lt_of_le_of_lt (tail_le_twice (half_pos hr) (δ := ε/4) ?_) (by linarith)
  intro a ha
  refine (hdef (y := a) ?_ t).le
  rw [Real.dist_eq,sub_zero]
  exact (abs_le.mpr ha).trans_lt (half_lt_self hr)

/-- Uniform concentration in a fixed interval at all times. -/
theorem range_of_angle (hc : AngleContinuous ν) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ t, 1-ε < (ν t).real {x | |x| ≤ R} := by
  intro ε hε
  obtain ⟨R,hR,ht⟩ := tail_of_angle hc ε hε
  refine ⟨R,hR,fun t => ?_⟩
  have he : {x : ℝ | |x| ≤ R}ᶜ = {x | R < |x|} := by ext; simp
  have hl := ht t
  rw [← he,measureReal_compl (measurableSet_le continuous_abs.measurable measurable_const),
    probReal_univ] at hl
  linarith

/-- The interval tail criterion implies tightness in the sense of
compact containment in the real line. -/
theorem tight_of_tail (htail :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ t, (ν t).real {x | R < |x|} < ε) :
    IsTightMeasureSet (Set.range ν) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases htop : ε = ∞
  · exact ⟨∅,isCompact_empty,fun _ _ => htop ▸ le_top⟩
  obtain ⟨R,_,ht⟩ := htail _ (ENNReal.toReal_pos hε.ne' htop)
  refine ⟨Set.Icc (-R) R,isCompact_Icc,?_⟩
  rintro _ ⟨t,rfl⟩
  have he : (Set.Icc (-R) R)ᶜ = {x | R < |x|} := by
    ext x
    rw [Set.mem_compl_iff,Set.mem_Icc,← abs_le,not_le]
    rfl
  rw [he]
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) htop).mp (ht t).le

/-- Uniform angle continuity implies tightness. -/
theorem tight_of_angle (hc : AngleContinuous ν) : IsTightMeasureSet (Set.range ν) :=
  tight_of_tail (tail_of_angle hc)

end Mbl.Counting.Escape
