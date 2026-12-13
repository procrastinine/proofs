module

public import Mbl.Probability.Pencil
public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Concentration under a one-coordinate resampling

For a correlated field vector it suffices to bound the law of one coordinate
when the others are held fixed. This is expressed by a resampling identity
and an interval mass bound. For product measures the identity follows from
Tonelli's theorem, so only the one-dimensional interval bounds remain.
-/

@[expose] public section
noncomputable section

open Finset MeasureTheory
open scoped ENNReal

namespace Mbl.Probability

/-- A uniform upper bound on the mass of a closed interval as a function
of its length. It may be linear, a power less than one, or non-power-like. -/
def IntervalBound (μ : Measure ℝ) (q : ℝ → ℝ≥0∞) : Prop :=
  ∀ x y : ℝ, x ≤ y → μ (Set.Icc x y) ≤ q (y - x)

variable {q : ℝ → ℝ≥0∞}

lemma intervalBound_of_dominated {μ : Measure ℝ} {ρ : ℝ≥0∞}
    (h : μ ≤ ρ • volume) :
    IntervalBound μ (fun r => ρ * ENNReal.ofReal r) := by
  intro x y _
  exact (h (Set.Icc x y)).trans_eq (by rw [smul_apply, Real.volume_Icc]; rfl)

lemma intervalBound_volume : IntervalBound volume ENNReal.ofReal := by
  intro x y _
  exact Real.volume_Icc.le

/-- A cover by m intervals of radius r gives the same probability bound
for any subset, with no measurability assumption on the covered set. -/
lemma IntervalBound.of_cover {μ : Measure ℝ} (hμ : IntervalBound μ q)
    {r : ℝ} (hr : 0 ≤ r) {m : ℕ} {t : Finset ℝ} (ht : t.card ≤ m)
    {E : Set ℝ} (hc : E ⊆ ⋃ x ∈ t, Set.Icc (x - r) (x + r)) :
    μ E ≤ m * q (2 * r) := by
  calc
    _ ≤ μ (⋃ x ∈ t, Set.Icc (x - r) (x + r)) := measure_mono hc
    _ ≤ ∑ x ∈ t, μ (Set.Icc (x - r) (x + r)) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ t, q (2 * r) := by
      refine sum_le_sum fun x _ => ?_
      exact (hμ _ _ (by linarith : x - r ≤ x + r)).trans_eq (by congr 1; ring)
    _ ≤ m * q (2 * r) := by
      rw [sum_const, nsmul_eq_mul]
      gcongr

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]

/-- Pair concentration for two Hermitian families with a common expansion
of their divided differences. -/
theorem Pencil.exceptional_measure {w : ℝ → τ → ℂ} (P : Pencil ι w) (Q : Pencil κ w)
    {μ : Measure ℝ} (hμ : IntervalBound μ q) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    μ (P.exceptional Q δ η) ≤
      2 * (Fintype.card τ * (Fintype.card ι * Fintype.card κ) : ℝ≥0∞) * q (8 * δ / η) := by
  obtain ⟨_, ht, _, hc⟩ := P.exceptional_cover Q hδ hη
  have h := hμ.of_cover (by positivity) ht hc
  rw [show 2 * (4 * δ / η) = 8 * δ / η by ring] at h
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h

/-- A pair-Wegner estimate with a transition test for the affine family.
This statement is valid for all interval bounds, even for singular laws. -/
theorem affine_pair_measure (A B : Matrix ι ι ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    {μ : Measure ℝ} (hμ : IntervalBound μ q) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    μ {s : ℝ | Visible (A + (s : ℂ) • B) B δ η} ≤
      2 * (Fintype.card ι : ℝ≥0∞) ^ 2 * q (8 * δ / η) := by
  obtain ⟨_, ht, hc⟩ := affine_pair_cover A B hA hB hδ hη
  have h := hμ.of_cover (by positivity) ht hc
  rw [show 2 * (4 * δ / η) = 8 * δ / η by ring] at h
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using h

variable {I : Type*} [DecidableEq I]

/-- A way to resample coordinate i without changing the joint law, with an
interval bound at almost every environment. A conditional law given all the
other fields is one such resampling. -/
def ConditionalBound (μ : Measure (I → ℝ)) (i : I) (q : ℝ → ℝ≥0∞) : Prop :=
  ∃ K : (I → ℝ) → Measure ℝ,
    (∀ᵐ x ∂μ, IntervalBound (K x) q) ∧
    ∀ S : Set (I → ℝ), MeasurableSet S →
      μ S = ∫⁻ x, K x (Function.update x i ⁻¹' S) ∂μ

/-- It is enough to control each one-dimensional section of a measurable
event against any law with the indicated interval bound. -/
theorem ConditionalBound.section_bound {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ]
    {i : I} (hi : ConditionalBound μ i q) {S : Set (I → ℝ)} (hS : MeasurableSet S)
    {p : ℝ≥0∞} (h : ∀ (x : I → ℝ) (ν : Measure ℝ), IntervalBound ν q → ν (Function.update x i ⁻¹' S) ≤ p) :
    μ S ≤ p := by
  obtain ⟨K, hK, hid⟩ := hi
  rw [hid S hS]
  calc
    _ ≤ ∫⁻ _x, p ∂μ := lintegral_mono_ae <| hK.mono fun x hx => h x (K x) hx
    _ = p := by simp

variable [Fintype I]

/-- Product probabilities need only the marginal interval bound at i.
All other coordinates can have arbitrary probability distributions. -/
theorem conditionalBound_pi (μ : I → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {i : I} (hi : IntervalBound (μ i) q) :
    ConditionalBound (Measure.pi μ) i q := by
  refine ⟨fun _ => μ i, Filter.Eventually.of_forall fun _ => hi, ?_⟩
  intro S hS
  let f : (I → ℝ) → ℝ≥0∞ := S.indicator 1
  let g : (I → ℝ) → ℝ≥0∞ := lmarginal μ {i} f
  have hf : Measurable f := measurable_const.indicator hS
  have hg : Measurable g := hf.lmarginal μ
  have hsg (x) : μ i (Function.update x i ⁻¹' S) = g x := by
    dsimp only [g]
    rw [lmarginal_singleton]
    have hpre := hS.preimage (measurable_update (a := i) x)
    rw [← lintegral_indicator_one hpre]
    rfl
  have hconst (x t) : g (Function.update x i t) = g x :=
    lmarginal_update_of_mem μ (mem_singleton_self i) f x t
  have he : (fun x => ∫⁻ s, g (Function.update x i s) ∂μ i) = g := by
    funext x
    simp only [hconst, lintegral_const, measure_univ, mul_one]
  have hl : lmarginal μ univ f = lmarginal μ univ g := by
    rw [lmarginal_erase' f hf (mem_univ i), lmarginal_erase' g hg (mem_univ i), he]
    dsimp only [g]
    rw [lmarginal_singleton]
  rw [lmarginal_univ, lmarginal_univ] at hl
  simp only [hsg]
  rw [← lintegral_indicator_one hS]
  exact congrFun hl 0

end Mbl.Probability

