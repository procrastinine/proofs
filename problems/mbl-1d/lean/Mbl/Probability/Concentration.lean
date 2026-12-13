module

public import Mbl.Probability.Disorder

/-!
# Events controlled by resampling a field

The probability of a resonance can be estimated by how far apart two
successful values of a single field can be. The estimate multiplies along
a sequence of resonances if each step uses a field that leaves all the
remaining events unchanged. This does not require independence.
-/

@[expose] public section
noncomputable section

open Finset MeasureTheory Function
open scoped ENNReal

namespace Mbl.Probability

variable {q : ℝ → ℝ≥0∞}

/-- A set whose points are at most r apart fits in one interval of length r.
An upper bound for intervals at exactly that length suffices. -/
lemma IntervalBound.of_diameter {ν : Measure ℝ} (hν : IntervalBound ν q)
    {r : ℝ} (hr : 0 ≤ r) {E : Set ℝ} (h : ∀ s ∈ E, ∀ t ∈ E, s - t ≤ r) :
    ν E ≤ q r := by
  rcases E.eq_empty_or_nonempty with he | he
  · simp [he]
  have hbd : BddBelow E := by
    obtain ⟨s, hs⟩ := he
    exact ⟨s - r, fun t ht => by linarith [h s hs t ht]⟩
  have hsub : E ⊆ Set.Icc (sInf E) (sInf E + r) := by
    intro s hs
    exact ⟨csInf_le hbd hs, sub_le_iff_le_add.mp (le_csInf he
      (fun t ht => by linarith [h s hs t ht]))⟩
  exact (measure_mono hsub).trans ((hν _ _ (by linarith)).trans_eq (by simp))

variable {I : Type*} [DecidableEq I] {μ : Measure (I → ℝ)} {i : I}

/-- Retain the probability of all conditions that are unaffected by the
resampling. Only the sections over those environments need a bound. -/
theorem ConditionalBound.section_inter (hi : ConditionalBound μ i q)
    {S T : Set (I → ℝ)} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hstable : ∀ x t, update x i t ∈ T → x ∈ T)
    {p : ℝ≥0∞} (h : ∀ x ∈ T, ∀ ν : Measure ℝ, IntervalBound ν q → ν (update x i ⁻¹' S) ≤ p) :
    μ (S ∩ T) ≤ p * μ T := by
  obtain ⟨K, hK, hid⟩ := hi
  rw [hid _ (hS.inter hT), ← lintegral_indicator_const hT]
  refine lintegral_mono_ae (hK.mono fun x hx => ?_)
  by_cases ht : x ∈ T
  · rw [Set.indicator_of_mem ht]
    exact (measure_mono (Set.preimage_mono Set.inter_subset_left)).trans (h x ht _ hx)
  · have he : update x i ⁻¹' (S ∩ T) = ∅ :=
      Set.eq_empty_of_forall_notMem fun t h => ht (hstable _ t h.2)
    simp [he]

/-- A scalar observable has a lower bound on its secant slope along a
coordinate, between any two samples in the specified event. -/
def SecantOn (F : (I → ℝ) → ℝ) (i : I) (κ : ℝ) (S : Set (I → ℝ)) : Prop :=
  ∀ x s t, update x i s ∈ S → update x i t ∈ S →
    κ * |s - t| ≤ |F (update x i s) - F (update x i t)|

theorem SecantOn.section_bound {ν : Measure ℝ} (hν : IntervalBound ν q)
    {F : (I → ℝ) → ℝ} {S : Set (I → ℝ)} {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 ≤ δ)
    (hs : SecantOn F i κ S) (hF : ∀ x ∈ S, |F x| ≤ δ) (x : I → ℝ) :
    ν (update x i ⁻¹' S) ≤ q (2 * δ / κ) := by
  apply hν.of_diameter (by positivity)
  intro s hxs t hxt
  apply (le_div_iff₀ hκ).mpr
  rw [mul_comm]
  calc
    _ ≤ κ * |s - t| := mul_le_mul_of_nonneg_left (le_abs_self _) hκ.le
    _ ≤ _ := hs x s t hxs hxt
    _ ≤ _ := by
      have hb := abs_sub (F (update x i s)) (F (update x i t))
      linarith [hF _ hxs, hF _ hxt]

/-- A small scalar gap, possibly restricted to a region where the secant
bound holds, costs a single interval probability. -/
theorem ConditionalBound.secant [IsProbabilityMeasure μ] (hi : ConditionalBound μ i q)
    {F : (I → ℝ) → ℝ} {S : Set (I → ℝ)} {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 ≤ δ)
    (hS : MeasurableSet S) (hs : SecantOn F i κ S) (hF : ∀ x ∈ S, |F x| ≤ δ) :
    μ S ≤ q (2 * δ / κ) :=
  hi.section_bound hS fun x _ hν => hs.section_bound hν hκ hδ hF x

/-- A difference of two measurable energies is a typical observable here. -/
theorem ConditionalBound.small_ball [IsProbabilityMeasure μ] (hi : ConditionalBound μ i q)
    {F : (I → ℝ) → ℝ} {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 ≤ δ) (hF : Measurable F)
    (hs : ∀ x s t, κ * |s - t| ≤ |F (update x i s) - F (update x i t)|) :
    μ {x | |F x| ≤ δ} ≤ q (2 * δ / κ) := by
  exact hi.secant hκ hδ (measurableSet_le (continuous_abs.measurable.comp hF)
    measurable_const) (fun x s t _ _ => hs x s t) (fun _ h => h)

end Mbl.Probability
