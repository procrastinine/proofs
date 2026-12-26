import Kpz.ModeExclusion.BrownianSplit

/-!
# Resampling a Brownian path in an independent environment

For two independent samples we keep the first environment and
replace just the increments on the chosen interval. The new path
and the retained environment have the original joint law.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal RealInnerProductSpace

namespace Kpz.ModeExclusion

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : Ω → ℝ → ℝ} {H : ℝ → Ω → ℝ → ℝ} {r : ℝ}

namespace SpatialBrownian

private lemma regroup {E F G : Type} [MeasurableSpace E] [MeasurableSpace F]
    [MeasurableSpace G] {X : Ω → E} {Y : Ω → F} {Z : Ω → G}
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (hi : IndepFun X Y μ) (hk : IndepFun (fun ω => (X ω,Y ω)) Z μ) :
    IndepFun (fun ω => (Y ω,Z ω)) X μ := by
  have hj : IndepFun Y Z μ := hk.comp measurable_snd measurable_id
  apply IndepFun.symm
  rw [indepFun_iff_map_prod_eq_prod_map_map hx.aemeasurable (hy.prodMk hz).aemeasurable,
    hj.map_prod_eq_prod_map_map hy.aemeasurable hz.aemeasurable,
    ← (measurePreserving_prodAssoc (μ.map X) (μ.map Y) (μ.map Z)).map_eq,
    ← hi.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable,
    ← hk.map_prod_eq_prod_map_map (hx.prodMk hy).aemeasurable hz.aemeasurable,
    Measure.map_map MeasurableEquiv.prodAssoc.measurable ((hx.prodMk hy).prodMk hz)]
  rfl

def splice (r : ℝ) (b i : ℝ → ℝ) (y : ℝ) := outerPart r b y + innerPart r i y

lemma splice_same (r : ℝ) {b : ℝ → ℝ} (hb : b 0 = 0) : splice r b b = b := by
  ext y
  simp [splice, outerPart, innerPart, hb]

lemma splice_inside {y : ℝ} (b i : ℝ → ℝ) (hy : y ∈ Set.Icc 0 r) :
    splice r b i y = i y - i 0 := by
  simp [splice, outerPart, innerPart, clip_id hy]

lemma splice_outside (hr : 0 ≤ r) (b i j : ℝ → ℝ) :
    ∃ c d, (∀ y ≤ 0, splice r b j y = splice r b i y + c) ∧
      (∀ y ≥ r, splice r b j y = splice r b i y + d) := by
  refine ⟨0,innerPart r j r - innerPart r i r,?_,?_⟩
  · intro y hy
    simp [splice, innerPart, clip_left hy]
  · intro y hy
    simp only [splice, innerPart, clip_right hr le_rfl, clip_right hr hy]
    ring

lemma continuous_splice (r : ℝ) {b i : ℝ → ℝ} (hb : Continuous b) (hi : Continuous i) :
    Continuous (splice r b i) := by
  unfold splice outerPart innerPart clip
  fun_prop

lemma splice_law {E : Type} [MeasurableSpace E] {K : Ω → E} (h : SpatialBrownian μ B)
    (hb : Measurable B) (h₀ : ∀ ω, B ω 0 = 0) (hk : Measurable K)
    (hi : IndepFun B K μ) (hr : 0 ≤ r) :
    IdentDistrib (fun p : Ω × Ω => (splice r (B p.1) (B p.2),K p.1))
      (fun ω => (B ω,K ω)) (μ.prod μ) μ := by
  have hm : Measurable (innerPart r) := by unfold innerPart; fun_prop
  have hn : Measurable (outerPart r) := by unfold outerPart; fun_prop
  let A := fun ω => (outerPart r (B ω),K ω)
  let D := innerPart r ∘ B
  have ma : Measurable A := (hn.comp hb).prodMk hk
  have md : Measurable D := hm.comp hb
  have hg : IndepFun A D μ := regroup md (hn.comp hb) hk (h.split hr).symm
    (hi.comp (hm.prodMk hn) measurable_id)
  have hl : IdentDistrib (Prod.map A D) (fun ω => (A ω,D ω)) (μ.prod μ) μ := by
    refine ⟨(ma.prodMap md).aemeasurable, (ma.prodMk md).aemeasurable,?_⟩
    rw [← Measure.map_prod_map _ _ ma md, hg.map_prod_eq_prod_map_map ma.aemeasurable
      md.aemeasurable]
  let e := fun p : ((ℝ → ℝ) × E) × (ℝ → ℝ) => ((fun y => p.1.1 y + p.2 y),p.1.2)
  have he : Measurable e := by unfold e; fun_prop
  have eq : e ∘ (fun ω => (A ω,D ω)) = fun ω => (B ω,K ω) := by
    funext ω
    exact Prod.ext (splice_same r (h₀ ω)) rfl
  have l := hl.comp he
  rw [eq] at l
  exact l

end SpatialBrownian

end Kpz.ModeExclusion
