import Kpz.ModeExclusion.Slab

/-!
# Extension from constant pulses to translated pulses

With a simple displacement depending on the mark, a pulse is a finite
sum of constant translates. Approximation of arbitrary displacements
uses the overlap formula and dominated convergence.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion


open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w : Ω → ℝ}

lemma slab_ae (ψ : Lp ℝ 2 μ) {a : Ω → ℝ} (ha : Measurable a) :
    ∀ᵐ z ∂μ.prod (volume : Measure ℝ), slab ψ ha z = slabValue ψ a z :=
  (slab_mem ψ ha).coeFn_toLp

variable [SFinite μ]

lemma slab_common (ψ φ : Lp ℝ 2 μ) {a : Ω → ℝ} (ha : Measurable a) :
    ⟪slab ψ ha,slab φ ha⟫ = ⟪ψ,φ⟫ := by
  rw [slab_inner,L2.inner_def]
  simp [overlap,mul_comm]

lemma slab_norm (ψ : Lp ℝ 2 μ) {a : Ω → ℝ} (ha : Measurable a) :
    ‖slab ψ ha‖ = ‖ψ‖ := by
  have h := slab_common ψ ψ ha
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- Embedding of the marks obtained by placing each on a unit interval. -/
def slabIso {a : Ω → ℝ} (ha : Measurable a) : Lp ℝ 2 μ →ₗᵢ[ℝ] MarkSpace μ where
  toFun ψ := slab ψ ha
  map_add' ψ φ := by
    apply Lp.ext
    have h := Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=(volume : Measure ℝ))
    filter_upwards [slab_ae (ψ+φ) ha,
      Lp.coeFn_add (slab ψ ha) (slab φ ha),slab_ae ψ ha,
      slab_ae φ ha,h.ae (Lp.coeFn_add ψ φ)] with z e e' ep ef ea
    rw [e,e',Pi.add_apply,ep,ef]
    simp only [slabValue,ea,Pi.add_apply]
    split <;> simp
  map_smul' c ψ := by
    apply Lp.ext
    have h := Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=(volume : Measure ℝ))
    filter_upwards [slab_ae (c • ψ) ha,
      Lp.coeFn_smul c (slab ψ ha),slab_ae ψ ha,
      h.ae (Lp.coeFn_smul c ψ)] with z e e' ep ea
    simp only [RingHom.id_apply,e,e',Pi.smul_apply,ep,slabValue,ea]
    split <;> simp
  norm_map' ψ := slab_norm ψ ha

lemma slab_tendsto {a : ℕ → Ω → ℝ} {b : Ω → ℝ}
    (ha : ∀ n, Measurable (a n)) (hb : Measurable b) (ψ : Lp ℝ 2 μ)
    (ht : ∀ x, Tendsto (fun n => a n x) atTop (𝓝 (b x))) :
    Tendsto (fun n => slab ψ (ha n)) atTop (𝓝 (slab ψ hb)) := by
  have hm := (Lp.stronglyMeasurable ψ).measurable
  have hi : Tendsto (fun n => ⟪slab ψ (ha n),slab ψ hb⟫)
      atTop (𝓝 ⟪slab ψ hb,slab ψ hb⟫) := by
    simp only [slab_inner]
    refine tendsto_integral_of_dominated_convergence (fun x => ψ x^2)
      (fun n => Measurable.aestronglyMeasurable
        ((hm.mul hm).mul (overlap_continuous.measurable.comp ((ha n).sub hb))))
      (Lp.memLp ψ).integrable_sq (fun n => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · rw [← sq,overlap,Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (le_max_right _ _))]
      exact mul_le_of_le_one_right (sq_nonneg _)
        (max_le (sub_le_self _ (abs_nonneg _)) zero_le_one)
    · exact (overlap_continuous.continuousAt.tendsto.comp
        ((ht x).sub_const (b x))).const_mul _
  have hz : Tendsto (fun n => ‖slab ψ (ha n) - slab ψ hb‖^2) atTop (𝓝 0) := by
    simp only [norm_sub_sq_real,slab_norm]
    rw [real_inner_self_eq_norm_sq,slab_norm] at hi
    convert ((tendsto_const_nhds (x:=‖ψ‖^2)).sub (hi.const_mul 2)).add_const (‖ψ‖^2)
      using 2
    ring
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hz.sqrt

omit [SFinite μ] in
lemma slab_simple (ψ : Lp ℝ 2 μ) (a : SimpleFunc Ω ℝ) :
    ∃ φ : ℝ → Lp ℝ 2 μ,
      slab ψ a.measurable = ∑ y ∈ a.range, slab (φ y) (measurable_const (a:=y)) := by
  let D := fun y => a ⁻¹' {y}
  have hi (y : ℝ) := (Lp.memLp ψ).indicator (a.measurableSet_fiber y).nullMeasurableSet
  let φ := fun y : ℝ => (hi y).toLp _
  refine ⟨φ,Lp.ext ?_⟩
  have h := Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=(volume : Measure ℝ))
  have hm : ∀ᵐ z ∂μ.prod (volume : Measure ℝ), ∀ y ∈ a.range,
      slab (φ y) (measurable_const (a:=y)) z =
        if a z.1 = y then slabValue ψ a z else 0 := by
    refine (eventually_all_finset _).2 fun y _ => ?_
    filter_upwards [slab_ae (φ y) (measurable_const (a:=y)),
      h.ae (hi y).coeFn_toLp] with z e ey
    rw [e]
    change φ y z.1 = (D y).indicator (fun x => ψ x) z.1 at ey
    by_cases he : a z.1 = y
    · simp [slabValue,ey,D,Set.indicator,he]
    · simp [slabValue,ey,D,Set.indicator,he]
  filter_upwards [slab_ae ψ a.measurable,
    Lp.coeFn_fun_finsetSum a.range (fun y => slab (φ y) (measurable_const (a:=y))),hm]
    with z e e' h'
  rw [e,e']
  have hz : a z.1 ∈ a.range := SimpleFunc.mem_range.mpr ⟨_,rfl⟩
  exact (sum_congr rfl h').trans (by simp [hz]) |>.symm

end Kpz.ModeExclusion
