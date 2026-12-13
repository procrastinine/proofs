import Kpz.Profile.ScatterSubgraph

/-!
# Coupling by two selections from the same finite law

For any measurable densities bounded by the common intensity, the
expected number of unmatched marks is exactly their L¹ distance. A
bounded test on either selection integrates against its own density.
-/

noncomputable section

open Set MeasureTheory Filter

namespace Kpz.Profile.Scatter

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ]
  {e f g : Y → ℝ}

def mismatch (f g : Y → ℝ) : Set (Y × ℝ) := under (f ⊔ g) \ under (f ⊓ g)

lemma measurable_mismatch (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet (mismatch f g) :=
  (under_measurable (hf.max hg)).diff (under_measurable (hf.min hg))

omit [MeasurableSpace Y] in
lemma matched {p : Y × ℝ} (h : p ∉ mismatch f g) : p ∈ under f ↔ p ∈ under g := by
  have h₁ := under_mono (f := f) (g := f ⊔ g) fun y => le_max_left _ _
  have h₂ := under_mono (f := g) (g := f ⊔ g) fun y => le_max_right _ _
  have h₃ := under_mono (f := f ⊓ g) (g := f) fun y => min_le_left _ _
  have h₄ := under_mono (f := f ⊓ g) (g := g) fun y => min_le_right _ _
  exact ⟨fun hf => h₄ (by_contra fun hc => h ⟨h₁ hf, hc⟩),
    fun hg => h₃ (by_contra fun hc => h ⟨h₂ hg, hc⟩)⟩

namespace Density

variable (h : Density μ e)

include h

lemma restrict (hf : Density μ f) (hle : ∀ y, f y ≤ e y) :
    (h.law : Measure (Y × ℝ)).restrict (under f) = (hf.law : Measure (Y × ℝ)) := by
  change ((μ.prod MeasureTheory.volume).restrict (under e)).restrict (under f) = _
  rw [Measure.restrict_restrict (under_measurable hf.measurable),
    inter_eq_self_of_subset_left (under_mono hle)]
  rfl

lemma count_under (hf : Density μ f) (hle : ∀ y, f y ≤ e y) :
    (h.law : Measure (Y × ℝ)).real (under f) = ∫ y, f y ∂μ := by
  rw [← measureReal_restrict_apply_univ, h.restrict hf hle]
  exact (measureReal_restrict_apply_univ _).trans hf.real_volume

lemma count_mismatch (hf : Density μ f) (hg : Density μ g)
    (hl : ∀ y, f y ≤ e y) (hr : ∀ y, g y ≤ e y) :
    (h.law : Measure (Y × ℝ)).real (mismatch f g) = ∫ y, |f y - g y| ∂μ := by
  have h₁ : ∀ y, (f ⊔ g) y ≤ e y := fun y => max_le (hl y) (hr y)
  have h₂ : ∀ y, (f ⊓ g) y ≤ e y := fun y => (min_le_left _ _).trans (hl y)
  have h₃ : Density μ (f ⊔ g) :=
    h.mono (hf.measurable.max hg.measurable) (fun y => le_max_of_le_left (hf.nonneg y)) h₁
  have h₄ : Density μ (f ⊓ g) :=
    h.mono (hf.measurable.min hg.measurable) (fun y => le_min (hf.nonneg y) (hg.nonneg y)) h₂
  rw [mismatch, measureReal_sdiff (under_mono (f := f ⊓ g) (g := f ⊔ g) (fun _ => min_le_max))
    (under_measurable h₄.measurable), h.count_under h₃ h₁, h.count_under h₄ h₂,
    ← integral_sub h₃.integrable h₄.integrable]
  exact integral_congr_ae (.of_forall fun y =>
    (max_sub_min_eq_abs (f y) (g y)).trans (abs_sub_comm _ _))

lemma selected_integral [Nonempty Y] (hf : Density μ f) (hle : ∀ y, f y ≤ e y)
    (F : Y → ℝ) (hm : Measurable F) {L : ℝ} (hb : ∀ y, |F y| ≤ L) :
    (h.law.mass : ℝ) * (∫ p, (under f).indicator (fun q => F q.1) p
      ∂(h.law.normalize : Measure (Y × ℝ))) = ∫ y, f y * F y ∂μ := by
  rw [mass_normalize_integral, integral_indicator (under_measurable hf.measurable),
    h.restrict hf hle, hf.integral F hm hb]

lemma count_preimage {S : Set Y} (hs : MeasurableSet S) :
    (h.law : Measure (Y × ℝ)).real (Prod.fst ⁻¹' S) = ∫ y in S, e y ∂μ := by
  let F := S.indicator (fun _ => (1 : ℝ))
  have hm : Measurable F := measurable_const.indicator hs
  have hb (y) : |F y| ≤ 1 := by simp [F, Set.indicator]; split <;> norm_num
  have hF := h.integral F hm hb
  have h₁ : (fun p : Y × ℝ => F p.1) = (Prod.fst ⁻¹' S).indicator (fun _ => (1 : ℝ)) := rfl
  have h₂ : (fun y => e y * F y) = S.indicator e := by
    funext y
    by_cases hy : y ∈ S <;> simp [F, hy]
  rw [h₁, integral_indicator_const _ (measurable_fst hs), smul_eq_mul, mul_one, h₂,
    integral_indicator hs] at hF
  exact hF

end Density

end Kpz.Profile.Scatter
