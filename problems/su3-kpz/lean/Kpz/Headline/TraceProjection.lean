module

public import Kpz.Headline.TraceCompact

/-!
# Integrable momentum tests

Every finite observation of the rows can be multiplied by any integrable
function of momentum. This uses the exact common momentum distribution on
the compact and the microscopic spaces.
-/

@[expose] public section
noncomputable section

open Set Real Filter MeasureTheory
open scoped Topology

namespace Kpz.Headline.Static.Views

variable {I X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : ℝ → Measure Y} {p : Y → ℝ} {ρ : Measure ℝ} {u : ℝ → Y → I → ℂ}
  {m : ℕ}

lemma Cluster.marginal (C : Cluster μ p ρ u) :
    (C.law : Measure (Views I)).map momentum = ρ := by
  rw [show momentum (I := I) = decode ∘ angle from rfl,
    ← Measure.map_map decode_measurable angle_continuous.measurable, C.fixed,
    Measure.map_map decode_measurable encode_continuous.measurable]
  have he : decode ∘ encode = id := funext fun x => tan_arctan x
  rw [he,Measure.map_id]

private lemma weighted_gap {ν : Measure X} {ρ₀ : Measure GaugeAngle}
    {r : X → GaugeAngle} (hr : Measurable r) (hρ₀ : ν.map r = ρ₀)
    {f g : GaugeAngle → ℝ} (hf : Integrable f ρ₀) (hg : Integrable g ρ₀)
    {a : X → ℝ} (ha : Measurable a) {B : ℝ} (hb : ∀ x, ‖a x‖ ≤ B) :
    dist (∫ x, f (r x) * a x ∂ν) (∫ x, g (r x) * a x ∂ν) ≤
      (∫ z, ‖f z - g z‖ ∂ρ₀) * B := by
  subst ρ₀
  have hi := (hf.comp_measurable hr).mul_bdd ha.aestronglyMeasurable (.of_forall hb)
  have hj := (hg.comp_measurable hr).mul_bdd ha.aestronglyMeasurable (.of_forall hb)
  simp only [Function.comp_apply] at hi hj
  rw [dist_eq_norm,← integral_sub hi hj,
    integral_map (f := fun z => ‖f z - g z‖) hr.aemeasurable (hf.sub hg).norm.aestronglyMeasurable,← integral_mul_const]
  apply (norm_integral_le_integral_norm _).trans
  refine integral_mono (hi.sub hj).norm
    (((hf.sub hg).norm.comp_measurable hr).mul_const _) ?_
  intro x
  change ‖f (r x) * a x - g (r x) * a x‖ ≤ ‖f (r x) - g (r x)‖ * B
  rw [← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)

lemma unit_bound {f : (Fin m → ℂ) → ℝ} (hf : Continuous f) :
    ∃ B > 0, ∀ z, (∀ j, ‖z j‖ = 1) → ‖f z‖ ≤ B := by
  let F := fun z : Fin m → UnitSpin => f (fun j => z j)
  have hF : Continuous F :=
    hf.comp (continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j))
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  refine ⟨max B 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun z hz => ?_⟩
  exact (hB (fun j => ⟨z j,by simp [hz]⟩) (mem_univ _)).trans (le_max_left _ _)

theorem Cluster.integrals [IsProbabilityMeasure ρ] (C : Cluster μ p ρ u)
    (hp : Measurable p) (hρ : ∀ N, (μ N).map p = ρ)
    (hm : ∀ N i, Measurable fun y => u N y i) (hu : ∀ N y i, ‖u N y i‖ = 1)
    (s : Fin m → I) {f : (Fin m → ℂ) → ℝ} (hf : Continuous f)
    {g : ℝ → ℝ} (hg : Integrable g ρ) :
    Tendsto (fun N => ∫ y, g (p y) * f (fun j => u N y (s j)) ∂μ N) C.W
      (𝓝 (∫ y, g (momentum y) * f (fun j => value y (s j)) ∂(C.law : Measure (Views I)))) := by
  let g' := g ∘ decode
  have hi : Integrable g' (ρ.map encode) := by
    have h : Integrable g ((ρ.map encode).map decode) := by
      rw [Measure.map_map decode_measurable encode_continuous.measurable,
        show decode ∘ encode = id from funext fun x => tan_arctan x,Measure.map_id]
      exact hg
    exact h.comp_measurable decode_measurable
  obtain ⟨B,hB,hb⟩ := unit_bound hf
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨G,hG,hGi⟩ := hi.exists_boundedContinuous_integral_sub_le
    (show 0 < ε / 3 / B from by positivity)
  have bound := (le_div_iff₀ hB).mp hG
  have ht := C.tests s (fun x z => G x * f z)
    ((G.continuous.comp continuous_fst).mul (hf.comp continuous_snd))
  filter_upwards [Metric.tendsto_nhds.mp ht (ε/3) (by positivity)] with N hn
  have hm' : Measurable (fun y => f (fun j => u N y (s j))) :=
    hf.measurable.comp (Measurable.of_eval fun j => hm N (s j))
  have hm'' : Measurable (fun y : Views I => f (fun j => value y (s j))) :=
    hf.measurable.comp (Measurable.of_eval fun j => (value_continuous _).measurable)
  have hN := (weighted_gap (encode_continuous.measurable.comp hp)
    (show (μ N).map (encode ∘ p) = ρ.map encode by
      rw [← Measure.map_map encode_continuous.measurable hp,hρ])
    hi hGi hm' (fun y => hb _ (fun j => hu N y (s j)))).trans bound
  have hc := (weighted_gap angle_continuous.measurable C.fixed hi hGi hm''
    (fun y => hb _ (fun j => value_unit y (s j)))).trans bound
  have he : ∀ x, g' (encode x) = g x := fun x => congrArg g (tan_arctan x)
  simp only [Function.comp_apply,he] at hN
  rw [dist_comm] at hc
  exact (dist_triangle4 _ _ _ _).trans_lt
    (lt_of_lt_of_eq (add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt hN hn) hc) (by ring))

end Kpz.Headline.Static.Views

