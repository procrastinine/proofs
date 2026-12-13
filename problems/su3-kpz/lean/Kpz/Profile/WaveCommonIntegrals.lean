module

public import Kpz.Profile.WaveCommonBounds
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Simultaneous bounds for integrated tests

For a bounded kernel, varying an integrable test changes its pairing
by at most a multiple of the test's L¹ distance. Since L¹ is separable
this extends an almost everywhere estimate to a common full set for
an arbitrary family of integrable tests.
-/

@[expose] public section
noncomputable section

open Filter Topology TopologicalSpace Set MeasureTheory
open scoped ENNReal

namespace Kpz.Profile.Cut

variable {X Y Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {μ : Measure X}


lemma test_dist {f g w : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (hw : Measurable w) (hb : ∀ u, ‖w u‖ ≤ 2) :
    dist (∫ u, f u * w u) (∫ u, g u * w u) ≤
      2 * dist (hf.toL1 f) (hg.toL1 g) := by
  have hi := hw.aestronglyMeasurable (μ := volume)
  have hb' : ∀ᵐ u, ‖w u‖ ≤ 2 := .of_forall hb
  have h : dist (hf.toL1 f) (hg.toL1 g) = ∫ u, ‖f u - g u‖ := by
    rw [L1.dist_eq_integral_dist]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toL1,hg.coeFn_toL1] with u hu hv
    rw [hu,hv,dist_eq_norm]
  rw [dist_eq_norm,← integral_sub (hf.mul_bdd hi hb') (hg.mul_bdd hi hb'),h,
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hf.sub hg).norm.const_mul 2) ?_
  refine .of_forall fun u => ?_
  rw [← sub_mul,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hb u) (norm_nonneg _)

theorem simultaneous_integrals (ν : X → Measure Ω) [∀ x, IsFiniteMeasure (ν x)]
    (w : X → Ω → ℝ → ℂ) (f : Y → ℝ → ℂ) (b : X → ℝ) (p : X → Prop)
    (hw : ∀ x, Measurable (Function.uncurry (w x))) (hb : ∀ x z u, ‖w x z u‖ ≤ 2)
    (hm : ∀ y, Measurable (f y)) (hi : ∀ y, Integrable (f y))
    (h : ∀ y, ∀ᵐ x ∂μ, p x →
      (∫ z, ‖∫ u, f y u * w x z u‖^2 ∂ν x) ≤ b x) :
    ∀ᵐ x ∂μ, p x → ∀ y, (∫ z, ‖∫ u, f y u * w x z u‖^2 ∂ν x) ≤ b x := by
  let F : Y → Lp ℂ 1 (volume : Measure ℝ) := fun y => (hi y).toL1 (f y)
  let : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  let : PseudoMetricSpace Y := PseudoMetricSpace.induced F inferInstance
  have hF : IsInducing F := ⟨rfl⟩
  let : SecondCountableTopology Y := hF.secondCountableTopology
  let g := fun x y z => ‖∫ u, f y u * w x z u‖^2
  have hgm (x y) : Measurable (g x y) := by
    have h' : Measurable (fun t : Ω × ℝ => f y t.2 * w x t.1 t.2) :=
      ((hm y).comp measurable_snd).mul (hw x)
    exact h'.stronglyMeasurable.integral_prod_right'.measurable.norm.pow_const _
  have hgc (x z) : Continuous (fun y => g x y z) := by
    have hl : LipschitzWith 2 (fun y => ∫ u, f y u * w x z u) := by
      refine lipschitzWith_iff_dist_le_mul.mpr fun y y' => ?_
      rw [NNReal.coe_ofNat]
      exact test_dist (hi y) (hi y') ((hw x).comp measurable_prodMk_left) (hb x z)
    exact hl.continuous.norm.pow _
  have hgi (x y) : Integrable (g x y) (ν x) := by
    refine (integrable_const ((∫ u, 2 * ‖f y u‖)^2)).mono' (hgm x y).aestronglyMeasurable ?_
    refine .of_forall fun z => ?_
    dsimp [g]
    rw [abs_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_of_norm_le
      ((hi y).norm.const_mul 2) (.of_forall fun u => ?_)) 2
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hb x z u) (norm_nonneg _)
  have he := simultaneous_bound (μ := μ) ν g (fun x _ => b x) (fun x => { _y : Y | p x })
    hgm (fun _ _ _ => sq_nonneg _) hgc (fun _ => continuous_const) (fun _ => isOpen_const)
    (fun y => (h y).mono fun x hx hp => ⟨hgi x y,hx hp⟩)
  exact he.mono fun _ hx hp y => (hx y hp).2

theorem simultaneous_windows (ν : X → Measure Ω) [∀ x, IsFiniteMeasure (ν x)]
    (w : X → Ω → ℝ → ℂ) (B : X → ℝ) (p : X → Prop) (M : ℝ)
    (hw : ∀ x, Measurable (Function.uncurry (w x))) (hb : ∀ x z u, ‖w x z u‖ ≤ 2)
    (h : ∀ (a b : ℝ) (f : ℝ → ℂ), -M ≤ a → b ≤ M → b-a ≤ 1 →
        Measurable f → (∀ u ∈ Icc a b, ‖f u‖ ≤ 1) →
        ∀ᵐ x ∂μ, p x → (∫ z, ‖∫ u in Icc a b, f u * w x z u‖^2 ∂ν x) ≤ B x) :
    ∀ᵐ x ∂μ, p x → ∀ (a b : ℝ) (f : ℝ → ℂ), -M ≤ a → b ≤ M → b-a ≤ 1 →
        Measurable f → (∀ u ∈ Icc a b, ‖f u‖ ≤ 1) →
        (∫ z, ‖∫ u in Icc a b, f u * w x z u‖^2 ∂ν x) ≤ B x := by
  let Y := {y : ℝ × ℝ × (ℝ → ℂ) // -M ≤ y.1 ∧ y.2.1 ≤ M ∧ y.2.1 - y.1 ≤ 1 ∧
      Measurable y.2.2 ∧ ∀ u ∈ Icc y.1 y.2.1, ‖y.2.2 u‖ ≤ 1}
  let F := fun y : Y => (Icc y.val.1 y.val.2.1).indicator y.val.2.2
  have hm (y : Y) : Measurable (F y) := y.property.2.2.2.1.indicator measurableSet_Icc
  have hi (y : Y) : Integrable (F y) := by
    refine (integrable_indicator_iff measurableSet_Icc).mpr ?_
    exact (integrable_const (1:ℝ)).mono' y.property.2.2.2.1.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Icc).mono y.property.2.2.2.2)
  have he (y : Y) (x z) : (∫ u, F y u * w x z u) =
      ∫ u in Icc y.val.1 y.val.2.1, y.val.2.2 u * w x z u := by
    rw [← integral_indicator measurableSet_Icc]
    simp only [F,indicator_mul_left]
  have hx := simultaneous_integrals (μ := μ) ν w F B p hw hb hm hi
    (fun y => by
      simp_rw [he]
      exact h y.val.1 y.val.2.1 y.val.2.2 y.property.1 y.property.2.1 y.property.2.2.1
        y.property.2.2.2.1 y.property.2.2.2.2)
  filter_upwards [hx] with x hk hk' a b f ha hb' hw' hm' hf
  let y : Y := ⟨(a,b,f),ha,hb',hw',hm',hf⟩
  have h' := hk hk' y
  simp_rw [he] at h'
  exact h'

end Kpz.Profile.Cut
