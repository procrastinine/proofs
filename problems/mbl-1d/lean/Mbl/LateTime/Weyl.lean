module

public import Mbl.LateTime.Characters

/-!
# From character averages to continuous phase observables

A bounded linear family of continuous time signals has zero limiting
mean for every continuous function of the phases as soon as it does
for the Fourier characters. We apply this to differences of two
phase distributions, allowing either one to include extra random
phases at each time.
-/

@[expose] public section
noncomputable section

open Finset MeasureTheory UnitAddTorus Filter
open scoped Topology

namespace Mbl.LateTime

variable {ι : Type*} [Fintype ι]

lemma mean_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} {r T : ℝ} (h : ∀ t, ‖f t‖ ≤ r) (ht : 0 < T) : ‖mean f T‖ ≤ r := by
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := T) (fun t _ => h t)
  rw [sub_zero, abs_of_pos ht] at hh
  rw [mean,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos ht,inv_mul_le_iff₀ ht,mul_comm]
  exact hh

variable (F : C(UnitAddTorus ι, ℂ) →ₗ[ℂ] (ℝ → ℂ))

private lemma span_mean (h : ∀ c, HasMean (F (mFourier c)) 0)
    (f : C(UnitAddTorus ι, ℂ)) (hf : f ∈ Submodule.span ℂ (Set.range mFourier)) :
    HasMean (F f) 0 := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c,rfl⟩ := hx
    exact h c
  | zero =>
    rw [map_zero]
    exact HasMean.const 0
  | add x y _ _ ha hb =>
    rw [map_add]
    simpa only [add_zero] using! ha.add hb
  | smul a x _ hx =>
    rw [map_smul]
    simpa only [mul_zero] using! hx.const_mul a

theorem character_test (hc : ∀ f, Continuous (F f)) (hn : ∀ f t, ‖F f t‖ ≤ 2 * ‖f‖)
    (h : ∀ c, HasMean (F (mFourier c)) 0) (f : C(UnitAddTorus ι, ℂ)) :
    HasMean (F f) 0 := by
  refine ⟨hc _, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have hh : f ∈ closure ↑(Submodule.span ℂ (Set.range (mFourier (d := ι)))) := by
    rw [← Submodule.topologicalClosure_coe, span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨g,hg,hd⟩ := Metric.mem_closure_iff.mp hh (ε/4) (by positivity)
  have ht := (span_mean F h g hg).tendsto
  filter_upwards [Metric.tendsto_nhds.mp ht (ε/2) (by positivity), eventually_gt_atTop (0:ℝ)]
    with T hT hT'
  have hm := mean_le (hn (f-g)) hT'
  have he : mean (F (f-g)) T = mean (F f) T - mean (F g) T := by
    rw [map_sub]
    unfold mean
    rw [← smul_sub, ← intervalIntegral.integral_sub
      ((hc f).intervalIntegrable _ _) ((hc g).intervalIntegrable _ _)]
    rfl
  rw [he, ← dist_eq_norm, ← dist_eq_norm] at hm
  exact (dist_triangle _ (mean (F g) T) _).trans_lt (by linarith)

section Observation

variable {α β : Type*} [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α]
    [CompactSpace α] [MeasurableSpace β] [TopologicalSpace β] [OpensMeasurableSpace β]
    [CompactSpace β] (μ : Measure α) [IsProbabilityMeasure μ]
    (P : C(ℝ × α, UnitAddTorus ι))

omit [Fintype ι] [MeasurableSpace α] [OpensMeasurableSpace α] [CompactSpace α] in
private lemma section_continuous (P : C(ℝ × α, UnitAddTorus ι)) (t : ℝ) :
    Continuous fun x => P (t,x) :=
  P.continuous.comp (continuous_const.prodMk continuous_id)

omit [Fintype ι] in
private lemma integrable_section (f : C(UnitAddTorus ι, ℂ)) (t : ℝ) :
    Integrable (fun x => f (P (t,x))) μ :=
  (f.continuous.comp (section_continuous P t)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The time signal obtained by averaging the additional coordinates. -/
def observation : C(UnitAddTorus ι, ℂ) →ₗ[ℂ] ℝ → ℂ where
  toFun f t := ∫ x, f (P (t,x)) ∂μ
  map_add' f g := by
    funext t
    exact integral_add (integrable_section μ P f t) (integrable_section μ P g t)
  map_smul' c f := by
    funext t
    exact integral_const_mul _ _

omit [Fintype ι] in
theorem observation_continuous (f : C(UnitAddTorus ι, ℂ)) :
    Continuous (observation μ P f) :=
  continuous_of_dominated (bound := fun _ => ‖f‖)
    (fun t => (integrable_section μ P f t).aestronglyMeasurable)
    (fun _ => Eventually.of_forall fun _ => f.norm_coe_le_norm _) (integrable_const _)
    (Eventually.of_forall fun _ =>
      f.continuous.comp (P.continuous.comp (continuous_id.prodMk continuous_const)))

omit [Fintype ι] in
theorem observation_bound (f : C(UnitAddTorus ι, ℂ)) (t : ℝ) :
    ‖observation μ P f t‖ ≤ ‖f‖ :=
  (norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => f (P (t,x)))
    (Eventually.of_forall fun _ => f.norm_coe_le_norm _)).trans_eq (by simp)

theorem same_average (ν : Measure β) [IsProbabilityMeasure ν]
    (Q : C(ℝ × β, UnitAddTorus ι))
    (h : ∀ c, HasMean (fun t => observation μ P (mFourier c) t -
      observation ν Q (mFourier c) t) 0) (f : C(UnitAddTorus ι, ℂ)) :
    HasMean (fun t => observation μ P f t - observation ν Q f t) 0 := by
  refine character_test (observation μ P - observation ν Q)
    (fun g => (observation_continuous μ P g).sub (observation_continuous ν Q g)) ?_ h f
  intro g t
  rw [two_mul]
  exact (norm_sub_le _ _).trans
    (add_le_add (observation_bound μ P g t) (observation_bound ν Q g t))

end Observation

end Mbl.LateTime
