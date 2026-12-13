module

public import Mbl.Jacobi.Sublevel
public import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Detecting a common energy without choosing a random root

For two open energy sets, an intersection can be tested on a countable
dense set. On any finite mesh the first common point begins a run in at
least one set. For a polynomial sublevel, different runs require distinct
threshold crossings. This gives a degree bound independent of the mesh.

-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Finset Matrix MeasureTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The previous point of a real mesh, or the given point itself if the
mesh has nothing below it. -/
def previous (F : Finset ℝ) (z : ℝ) : ℝ :=
  if h : (F.filter (· < z)).Nonempty then (F.filter (· < z)).max' h else z

theorem previous_bounds {F : Finset ℝ} {x z : ℝ} (hx : x ∈ F) (hxz : x < z) :
    previous F z ∈ F ∧ x ≤ previous F z ∧ previous F z < z := by
  have h : x ∈ F.filter (· < z) := mem_filter.mpr ⟨hx, hxz⟩
  have hn : (F.filter (· < z)).Nonempty := ⟨x, h⟩
  rw [previous, dite_eq_left hn]
  have he := mem_filter.mp (max'_mem _ hn)
  exact ⟨he.1, le_max' _ _ h, he.2⟩

/-- A point is sampled in the set while its predecessor, if present,
is sampled outside the set. -/
def Start (F : Finset ℝ) (A : ℝ → Prop) (z : ℝ) : Prop :=
  A z ∧ (previous F z = z ∨ ¬ A (previous F z))

theorem start_of_first {F : Finset ℝ} {A B : ℝ → Prop}
    (h : ∃ z ∈ F, A z ∧ B z) :
    ∃ z ∈ F, (Start F A z ∧ B z) ∨ (Start F B z ∧ A z) := by
  classical
  let s := F.filter fun z => A z ∧ B z
  obtain ⟨x, hx, he⟩ := h
  have hn : s.Nonempty := ⟨x, mem_filter.mpr ⟨hx, he⟩⟩
  let z := s.min' hn
  obtain ⟨hz, ha, hb⟩ := mem_filter.mp (min'_mem _ hn)
  refine ⟨z, hz, ?_⟩
  by_cases hp : previous F z = z
  · exact Or.inl ⟨⟨ha, Or.inl hp⟩, hb⟩
  by_cases hu : A (previous F z)
  · refine Or.inr ⟨⟨hb, Or.inr ?_⟩, ha⟩
    intro hv
    have hne : (F.filter (· < z)).Nonempty := by
      by_contra h'
      exact hp (by simp [previous, h'])
    have hpr : previous F z ∈ F.filter (· < z) := by
      rw [previous, dite_eq_left hne]
      exact max'_mem _ _
    have hmem : previous F z ∈ s := mem_filter.mpr ⟨(mem_filter.mp hpr).1, hu, hv⟩
    exact (mem_filter.mp hpr).2.not_ge (min'_le _ _ hmem)
  · exact Or.inl ⟨⟨ha, Or.inr hu⟩, hb⟩

theorem start_measurable {A : Ω → ℝ → Prop}
    (h : ∀ z, MeasurableSet {x | A x z}) (F : Finset ℝ) (z : ℝ) :
    MeasurableSet {x | Start F (A x) z} := by
  by_cases he : previous F z = z
  · simpa only [Start, he, true_or, and_true] using h z
  · simp only [Start, he, false_or]
    exact (h z).inter (h _).compl

open scoped Classical in
/-- A pointwise bound on the number of selected tests controls the sum
of their probabilities. -/
theorem sum_tests_le {K : ℕ} (F : Finset ℝ) (A : Ω → ℝ → Prop)
    (hh : ∀ z, MeasurableSet {x | A x z})
    (hc : ∀ x, (F.filter (A x)).card ≤ K) :
    ∑ z ∈ F, μ {x | A x z} ≤ (K : ℝ≥0∞) := by
  let f : ℝ → Ω → ℝ≥0∞ := fun z => {x | A x z}.indicator (fun _ => 1)
  have hf (z : ℝ) : Measurable (f z) := measurable_const.indicator (hh z)
  have he (z : ℝ) : μ {x | A x z} = ∫⁻ x, f z x ∂μ := by
    rw [show f z = _ from rfl, lintegral_indicator_const (hh z), one_mul]
  simp_rw [he]
  rw [← lintegral_finsetSum _ (fun z _ => hf z)]
  refine (lintegral_mono (g := fun _ => (K : ℝ≥0∞)) ?_).trans_eq (by simp)
  intro x
  change ∑ z ∈ F, f z x ≤ (K : ℝ≥0∞)
  have hp (z : ℝ) : f z x = if A x z then 1 else 0 := by
    by_cases h : A x z <;> simp [f, h]
  simp_rw [hp]
  rw [Finset.sum_boole]
  exact_mod_cast hc x

open scoped Classical in
theorem first_test_bound {A B : Ω → ℝ → Prop} {K : ℕ} {p : ℝ≥0∞}
    (F : Finset ℝ) (ha : ∀ z, MeasurableSet {x | A x z})
    (hc : ∀ x, (F.filter (Start F (A x))).card ≤ K)
    (hp : ∀ z, μ ({x | B x z} ∩ {x | Start F (A x) z}) ≤ p * μ {x | Start F (A x) z}) :
    μ {x | ∃ z ∈ F, Start F (A x) z ∧ B x z} ≤ p * K := by
  refine (measure_mono (t := ⋃ z ∈ F, {x | B x z} ∩ {x | Start F (A x) z}) ?_).trans ?_
  · rintro x ⟨z, hz, h₁, h₂⟩
    exact Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ⟨hz, h₂, h₁⟩⟩
  · refine (measure_biUnion_finset_le _ _).trans ((sum_le_sum fun z _ => hp z).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_right (sum_tests_le F _ (start_measurable ha F) hc) _

omit [IsProbabilityMeasure μ] in
/-- A mesh-uniform estimate for two open energy sets extends to all real
energies without any measurability assumption on the projection. -/
theorem dense_mesh {A B : Ω → ℝ → Prop} {p : ℝ≥0∞}
    (ho : ∀ x, IsOpen {z | A x z ∧ B x z})
    (hb : ∀ F : Finset ℝ, μ {x | ∃ z ∈ F, A x z ∧ B x z} ≤ p) :
    μ {x | ∃ z, A x z ∧ B x z} ≤ p := by
  let E : Finset ℚ → Set Ω := fun s => {x | ∃ z ∈ s.image (fun q : ℚ => (q : ℝ)), A x z ∧ B x z}
  have hm : Monotone E := by
    rintro s t h x ⟨z, hz, hab⟩
    exact ⟨z, Finset.image_subset_image h hz, hab⟩
  refine (measure_mono (t := ⋃ s, E s) ?_).trans ?_
  · rintro x ⟨z, hz⟩
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open (ho x) ⟨z, hz⟩
    exact Set.mem_iUnion.mpr ⟨{q}, q, Finset.mem_image.mpr ⟨q, by simp, rfl⟩, hq⟩
  · rw [hm.measure_iUnion]
    exact iSup_le fun s => hb _

open Polynomial in
open scoped Classical in
/-- The number of entrances on an arbitrary finite mesh is bounded by
twice the polynomial degree plus one, including constant polynomials. -/
theorem polynomial_starts (F : Finset ℝ) (p : ℝ[X]) (δ : ℝ) :
    (F.filter (Start F (fun z => |p.eval z| < δ))).card ≤ 2 * p.natDegree + 1 := by
  let s := F.filter (Start F (fun z => |p.eval z| < δ))
  rw [← Fintype.card_coe]
  refine Mbl.Jacobi.crossing_card (p := p) (δ := δ) (fun i : s => i.val)
    Subtype.val_injective (fun i => (mem_filter.mp i.property).2.1) ?_
  intro i j hij
  have hi := mem_filter.mp i.property
  have hj := mem_filter.mp j.property
  obtain ⟨_, hl, hr⟩ := previous_bounds hi.1 hij
  have hge := le_of_not_gt (hj.2.2.resolve_left hr.ne)
  obtain ⟨u, hu, he⟩ := intermediate_value_Ioc hl (continuous_abs.comp p.continuous).continuousOn
    (show δ ∈ Set.Ioc |p.eval i.val| |p.eval (previous F j.val)| from ⟨hi.2.1, hge⟩)
  exact ⟨u, he, hu.1, hu.2.trans_lt hr⟩

open scoped Classical in
/-- Two sublevel sets may depend on the same disorder. It suffices to
control the first-point test of each with the other sampled at that
fixed energy. -/
theorem pair_mesh {A B : Ω → ℝ → Prop} {K L : ℕ} {p q : ℝ≥0∞}
    (ha : ∀ z, MeasurableSet {x | A x z}) (hb : ∀ z, MeasurableSet {x | B x z})
    (ho : ∀ x, IsOpen {z | A x z ∧ B x z})
    (hka : ∀ (F : Finset ℝ) x, (F.filter (Start F (A x))).card ≤ K)
    (hkb : ∀ (F : Finset ℝ) x, (F.filter (Start F (B x))).card ≤ L)
    (hp : ∀ F z, μ ({x | B x z} ∩ {x | Start F (A x) z}) ≤ p * μ {x | Start F (A x) z})
    (hq : ∀ F z, μ ({x | A x z} ∩ {x | Start F (B x) z}) ≤ q * μ {x | Start F (B x) z}) :
    μ {x | ∃ z, A x z ∧ B x z} ≤ p * K + q * L := by
  refine dense_mesh ho fun F => ?_
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add (first_test_bound F ha (hka F) (hp F))
      (first_test_bound F hb (hkb F) (hq F))))
  intro x h
  obtain ⟨z, hz, he | he⟩ := start_of_first (A := A x) (B := B x) h
  · exact Or.inl ⟨z, hz, he⟩
  · exact Or.inr ⟨z, hz, he⟩

end Mbl.Localization
