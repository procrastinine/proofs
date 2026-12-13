module

public import Mbl.Probability.Front.Annuli

/-!
# Nested intervals with simultaneous additional tests

The intervals are selected from the same sample as the tests.
A union bound first controls all eligible pairs, so the test
probability need only be known for deterministic pairs. It is
enough to bound failure on the event that all other sites are
ordinary and the specified pair separates.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Finset

namespace Mbl.Probability.Front

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {σ : ℤ → MeasurableSpace Ω} {s : ℕ → ℕ} {O D : ℕ → ℤ → Set Ω}
    {C c : ℝ} {P : Ω → ℕ → ℤ → ℤ → Prop} {β : ℕ → ℝ}

/-- The bound on each deterministic pair is multiplied by the
number of choices before applying the first Borel–Cantelli lemma. -/
theorem eventual_tests
    (hsum : Summable (fun m => ((↑(s m/10 + 1 : ℕ) : ℝ)^2) * β m))
    (ht : ∀ᶠ m in atTop, ∀ l ∈ leftSites (s m), ∀ r ∈ rightSites (s m),
      μ.real {ω | Records s O D ω m l r ∧ ¬ P ω m l r} ≤ β m) :
    ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ∀ l r, Records s O D ω m l r → P ω m l r := by
  let pairsAt := fun m => leftSites (s m) ×ˢ rightSites (s m)
  let bad := fun m (a : ℤ × ℤ) => {ω | Records s O D ω m a.1 a.2 ∧ ¬ P ω m a.1 a.2}
  let F := fun m => ⋃ a ∈ pairsAt m, bad m a
  have hf : ∀ᶠ m in atTop, μ.real (F m) ≤ ((↑(s m/10+1 : ℕ) : ℝ)^2) * β m := by
    filter_upwards [ht] with m hm
    refine (measureReal_biUnion_finset_le (pairsAt m) (bad m)).trans ?_
    have h : ∑ a ∈ pairsAt m, μ.real (bad m a) ≤ ∑ _a ∈ pairsAt m, β m :=
      sum_le_sum (fun a ha => hm _ (mem_product.mp ha).1 _ (mem_product.mp ha).2)
    simpa only [sum_const, nsmul_eq_mul, pairsAt, card_product, left_card, right_card,
      Nat.cast_mul, sq] using h
  filter_upwards [ae_eventually_avoid hsum hf] with ω hω
  filter_upwards [hω] with m hm
  intro l r h
  by_contra hn
  exact hm (Set.mem_iUnion₂.mpr ⟨(l,r), mem_product.mpr ⟨h.1,h.2.1⟩, h, hn⟩)

theorem TrialLaw.select (h : TrialLaw σ μ s O D C c) (hs : Radii s)
    (hP : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ∀ l r, Records s O D ω m l r → P ω m l r) :
    ∀ᵐ ω ∂μ, ∃ (k : ℕ → ℕ) (l r : ℕ → ℤ), StrictMono k ∧
      (∀ j, k (j+1) ≤ k j + trialWidth (k j) + 1) ∧
      (∀ j, 0 < s (k j) ∧ 4*s (k j) < s (k (j+1)) ∧
        Records s O D ω (k j) (l j) (r j) ∧ P ω (k j) (l j) (r j)) := by
  let Q := fun (ω : Ω) m => 0 < s m ∧ (∀ n > m, 4*s m < s n) ∧
    ∃ l r, Records s O D ω m l r ∧ P ω m l r
  have hQ : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ω ∈ trial s O D m → Q ω m := by
    filter_upwards [h.eventual_records hs, hP] with ω hω hp
    filter_upwards [hs.grows.eventually (eventually_gt_atTop 0), hs.skip, hω, hp]
      with m hm hm' hw ht
    intro htrial
    obtain ⟨l,r,hlr⟩ := hw htrial
    exact ⟨hm,hm',l,r,hlr,ht l r hlr⟩
  filter_upwards [ae_select_successes (h.successes hs) hQ] with ω hω
  obtain ⟨k,hk,hg,hw⟩ := hω
  choose l r hlr using fun j => (hw j).2.2
  exact ⟨k,l,r,hk,hg,fun j =>
    ⟨(hw j).1, (hw j).2.1 _ (hk (Nat.lt_succ_self j)), hlr j⟩⟩

/-- The detected pair has the prescribed distances from the cut.
Its members lie on opposite sides and every other site through
twice the trial radius is ordinary. -/
structure Separating (O D : ℕ → ℤ → Set Ω) (ω : Ω) (m : ℕ) (l r : ℤ) : Prop where
  negative : l < 0
  positive : 0 < r
  left : (radius m : ℤ) ≤ -l ∧ 10*(-l) ≤ 11*(radius m : ℤ)
  right : (radius m : ℤ) ≤ r ∧ 10*r ≤ 11*(radius m : ℤ)
  first : ω ∈ D m l
  second : ω ∈ D m r
  ordinary : ∀ i : ℤ, |i| ≤ 2*(radius m : ℤ) → i ≠ l → i ≠ r → ω ∈ O m i

omit mΩ in
lemma Records.separating {ω : Ω} {m : ℕ} {l r : ℤ} (h : Records radius O D ω m l r) :
    Separating O D ω m l r := by
  obtain ⟨hl,hr,hd,hd',ho⟩ := h
  simp only [leftSites, rightSites, mem_Icc] at hl hr
  have hp : 0 < radius m := by unfold radius; positivity
  exact ⟨by omega,by omega,by omega,by omega,hd,hd',fun i hi => ho i (mem_box.mpr hi)⟩

/-- A single sequence works simultaneously for all the additional
tests aggregated into P. Every selected interval passes. -/
theorem TrialLaw.nested (h : TrialLaw σ μ radius O D C c)
    (hsum : Summable (fun m => ((↑(radius m/10 + 1 : ℕ) : ℝ)^2) * β m))
    (ht : ∀ᶠ m in atTop, ∀ l ∈ leftSites (radius m), ∀ r ∈ rightSites (radius m),
      μ.real {ω | Records radius O D ω m l r ∧ ¬ P ω m l r} ≤ β m) :
    ∀ᵐ ω ∂μ, ∃ (k : ℕ → ℕ) (l r : ℕ → ℤ), StrictMono k ∧
      Mbl.Front.Scales (fun j => (radius (k j) : ℝ)) ∧
      (∀ j, 4*radius (k j) < radius (k (j+1)) ∧
        Separating O D ω (k j) (l j) (r j) ∧ P ω (k j) (l j) (r j)) := by
  filter_upwards [h.select radius_radii (eventual_tests hsum ht)] with ω hω
  obtain ⟨k,l,r,hk,hg,hw⟩ := hω
  exact ⟨k,l,r,hk,selected_scales hk hg,fun j =>
    ⟨(hw j).2.1,(hw j).2.2.1.separating,(hw j).2.2.2⟩⟩

theorem TrialLaw.nested_without_tests (h : TrialLaw σ μ radius O D C c) :
    ∀ᵐ ω ∂μ, ∃ (k : ℕ → ℕ) (l r : ℕ → ℤ), StrictMono k ∧
      Mbl.Front.Scales (fun j => (radius (k j) : ℝ)) ∧
      (∀ j, 4*radius (k j) < radius (k (j+1)) ∧ Separating O D ω (k j) (l j) (r j)) := by
  filter_upwards [h.select (P := fun _ _ _ _ => True) radius_radii
    (Eventually.of_forall (fun _ => Eventually.of_forall (fun _ _ _ _ => trivial)))] with ω hω
  obtain ⟨k,l,r,hk,hg,hw⟩ := hω
  exact ⟨k,l,r,hk,selected_scales hk hg,fun j =>
    ⟨(hw j).2.1,(hw j).2.2.1.separating⟩⟩

end Mbl.Probability.Front
