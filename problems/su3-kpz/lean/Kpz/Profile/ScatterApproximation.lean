import Kpz.Profile.ScatterSmooth
import Kpz.Profile.ScatterLipschitz

/-!
# Simultaneous approximation of all planes

Each independent rotation introduces a small mean absolute error while
preserving the translation estimates in all other coordinates. Summing
these errors yields an approximation cost linear in the number of planes.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory Kpz.CurrentBound
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {α d : Type} [Fintype α] [DecidableEq α] [Fintype d] [DecidableEq d] [Nonempty d]
  {ν : α → Measure (Plane d)} [∀ i, IsProbabilityMeasure (ν i)]
  {f : (α → Plane d) → ℝ} {h δ M R B : ℝ}

private lemma abs_triangle_integral {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [CompactSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f g k : X → ℝ} (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    (∫ p, |k p - f p| ∂μ) ≤ (∫ p, |k p - g p| ∂μ) + (∫ p, |g p - f p| ∂μ) := by
  have h₁ : Integrable (fun p => |k p - g p|) μ := Coherent.integrable_cont (hk.sub hg).abs
  have h₂ : Integrable (fun p => |g p - f p|) μ := Coherent.integrable_cont (hg.sub hf).abs
  rw [← integral_add h₁ h₂]
  exact integral_mono (Coherent.integrable_cont (hk.sub hf).abs) (h₁.add h₂)
    (fun _ => abs_sub_le _ _ _)

lemma approximate_subset (hν : Invariant ν) (hf : Continuous f) (hh : 0 < h) (hR : 0 ≤ R)
    (hm : ∀ p, |f p| ≤ M) (hr : ∀ j u, translation ν f j u ≤ R * dist u 1)
    (S : Finset α) :
    ∃ g : (α → Plane d) → ℝ, Continuous g ∧ (∀ p, |g p| ≤ M) ∧
      (∫ p, |g p - f p| ∂Measure.pi ν) ≤ (S.card : ℝ) * (R * h) ∧
      (∀ k ∈ S, ∀ p u, |g (act k u p) - g p| ≤ 4 * coneFactor d * M / h * dist u 1) ∧
      (∀ k ∉ S, ∀ u, translation ν g k u ≤ R * dist u 1) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨f, hf, hm, by simp, by simp, fun k _ => hr k⟩
  | @insert k S hk ih =>
    obtain ⟨g, hg, hm', he, hl, ht⟩ := ih
    refine ⟨smooth h k g, smooth_continuous _ _ hg, smooth_bound hh _ hg hm', ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hk, Nat.cast_succ, add_mul, one_mul, add_comm]
      exact (abs_triangle_integral hf hg (smooth_continuous h k hg)).trans
        (add_le_add (smooth_error hh hg hR (ht k hk)) he)
    · intro i hi p u
      by_cases h' : i = k
      · subst i
        exact smooth_rotate hh k hg hm' p u
      exact smooth_rotate_other hh h' hg (hl i ((Finset.mem_insert.mp hi).resolve_left h')) p u
    · intro i hi u
      obtain ⟨hi₁, hi₂⟩ := not_or.mp (mt Finset.mem_insert.mpr hi)
      exact (smooth_translation_other hh hν hi₁ hg u).trans (ht i hi₂ u)

lemma abs_square_error {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [CompactSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hm : ∀ p, |f p| ≤ M) (hm' : ∀ p, |g p| ≤ M) :
    (∫ p, (f p - g p) ^ 2 ∂μ) ≤ 2 * M * (∫ p, |g p - f p| ∂μ) := by
  rw [← integral_const_mul]
  refine integral_mono (Coherent.integrable_cont ((hf.sub hg).pow 2))
    (Coherent.integrable_cont (continuous_const.mul (hg.sub hf).abs)) ?_
  intro p
  have ht : |f p - g p| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hm p, hm' p])
  change (f p - g p) ^ 2 ≤ 2 * M * |g p - f p|
  rw [abs_sub_comm, ← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)

/-- The input hypothesis is only an integrated translation estimate.
For a permutation it follows from the rational degree calculation. -/
theorem approximate (hν : Invariant ν) (hf : Continuous f) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hm : ∀ p, |f p| ≤ M)
    (hr : ∀ j u, translation ν f j u ≤ R * dist u 1)
    (he : 2 * M * (Fintype.card α : ℝ) * R ≤ B) (hl : 8 * coneFactor d * M ≤ B) :
    Approximable (Measure.pi ν) frameDistance B δ f := by
  have hh : 0 < δ ^ 2 := by positivity
  obtain ⟨g, hg, hm', hcost, hrot, _⟩ := approximate_subset hν hf hh hR hm hr Finset.univ
  refine ⟨g, hg, ?_, ?_⟩
  · rw [Finset.card_univ] at hcost
    calc
      _ ≤ _ := abs_square_error hf hg hm hm'
      _ ≤ 2 * M * ((Fintype.card α : ℝ) * (R * δ ^ 2)) :=
        mul_le_mul_of_nonneg_left hcost (by positivity)
      _ = (2 * M * (Fintype.card α : ℝ) * R) * δ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right he hh.le
  · have hd := one_le_coneFactor d
    have hl' : M ≤ 4 * coneFactor d * M / δ ^ 2 := by
      apply (le_div_iff₀ hh).mpr
      rw [mul_comm M]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hM
    intro p q
    refine (register_lipschitz (hM.trans hl') hl' hm'
      (fun k => hrot k (Finset.mem_univ _)) p q).trans ?_
    have hn : 0 ≤ frameDistance (p, q) := Finset.sum_nonneg fun _ _ => hn_nonneg _
    apply mul_le_mul_of_nonneg_right _ hn
    rw [← mul_div_assoc, show 2 * (4 * coneFactor d * M) = 8 * coneFactor d * M by ring]
    exact div_le_div_of_nonneg_right hl hh.le

end Kpz.Profile.Scatter
