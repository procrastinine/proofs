import Kpz.ModeExclusion.BrownianSplice

/-!
# Transferring spatial Brownian laws

Pinning a height changes none of its increments. If we then
replace that path by one with the same law, all finite collections
of increments still have their original joint laws.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal RealInnerProductSpace

namespace Kpz.ModeExclusion

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : Ω → ℝ → ℝ} {H : ℝ → Ω → ℝ → ℝ} {r : ℝ}

section

variable {Υ : Type} [MeasurableSpace Υ] {ν : Measure Υ} [IsProbabilityMeasure ν]
  {D : Υ → ℝ → ℝ}

private lemma independent_transfer {p : ℕ} {X : Fin p → Ω → ℝ} {Y : Fin p → Υ → ℝ}
    (h : IdentDistrib (fun ω i => X i ω) (fun ω i => Y i ω) μ ν)
    (hi : iIndepFun X μ) : iIndepFun Y ν := by
  have hd : ∀ i, IdentDistrib (X i) (Y i) μ ν := fun i => h.comp (measurable_pi_apply i)
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (hd i).aemeasurable_fst] at hi
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (hd i).aemeasurable_snd, ← h.map_eq, hi]
  exact congrArg Measure.pi (funext fun i => (hd i).map_eq)

omit [IsProbabilityMeasure μ] in
lemma SpatialBrownian.pin (h : SpatialBrownian μ B) (b : Ω → ℝ) :
    SpatialBrownian μ (fun ω y => B ω y - b ω) := by
  constructor
  · filter_upwards [h.paths] with ω hw
    exact hw.sub continuous_const
  · intro n t ht
    simpa only [sub_sub_sub_cancel_right] using h.independent n t ht
  · intro x y hxy
    simpa only [sub_sub_sub_cancel_right] using h.law x y hxy

lemma SpatialBrownian.transfer (h : SpatialBrownian μ B) (hd : IdentDistrib B D μ ν)
    (hc : ∀ᵐ ω ∂ν, Continuous (D ω)) : SpatialBrownian ν D := by
  refine ⟨hc,?_,?_⟩
  · intro n t ht
    exact independent_transfer (hd.comp (u := fun (b : ℝ → ℝ) (i : Fin n) => b (t i.succ) - b (t i.castSucc))
      (by fun_prop)) (h.independent n t ht)
  · intro x y hxy
    exact (hd.comp (u := fun (b : ℝ → ℝ) => b y - b x) (by fun_prop)).hasLaw (h.law x y hxy)

lemma BrownianGrid.transfer (h : BrownianGrid μ B) (hd : IdentDistrib B D μ ν) :
    BrownianGrid ν D := by
  have diff (x δ : ℝ) : IdentDistrib (increment B x δ) (increment D x δ) μ ν :=
    hd.comp (u := fun (b : ℝ → ℝ) => (Real.sqrt (2*δ))⁻¹ * (b (x+δ)-b x)) (by fun_prop)
  constructor
  · intro p x δ hδ
    have ht := h.standard p x δ hδ
    refine ⟨fun i => (diff _ _).hasLaw (ht.normal i),?_⟩
    apply independent_transfer _ ht.independent
    exact hd.comp (u := fun (b : ℝ → ℝ) (i : Fin p) => (Real.sqrt (2*δ))⁻¹ *
      (b (x + (i:ℝ)*δ + δ) - b (x + (i:ℝ)*δ))) (by fun_prop)
  · intro x y δ η hδ hη a c
    obtain ⟨v,hv⟩ := h.normal x y δ η hδ hη a c
    exact ⟨v,(hd.comp (u := fun (b : ℝ → ℝ) =>
      a * ((Real.sqrt (2*δ))⁻¹ * (b (x+δ)-b x)) +
      c * ((Real.sqrt (2*η))⁻¹ * (b (y+η)-b y))) (by fun_prop)).hasLaw hv⟩

end

end Kpz.ModeExclusion
