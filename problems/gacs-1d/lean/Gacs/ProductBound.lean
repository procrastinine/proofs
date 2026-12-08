import Gacs.Noise

/-!
# From Gács's perturbation to Toom's product bound

Proved here, for a finite alphabet with measurable singletons and a probability measure:

* `GacsPerturbationV1.toV2`: the v1 condition implies the v2 condition.
* `GacsPerturbation.sameTime`: `μ(updates (t,x), x ∈ I, all violated) ≤ ε ^ |I|`.
* `GacsPerturbation.productBounded`: the space-time product bound `ProductBounded`, by
  induction on time. The v2 elementary form suffices: the event "all earlier updates of `A` are
  violated" is not measurable for `past t` (the violations of the updates `(t-1, y)` involve the
  configuration at time `t`), but on each cylinder `{η(x,t) = s x, x ∈ window}` with a window
  containing all those `y` it coincides with an event of `past t`, and the window is arbitrary.

The converse (`ProductBounded → GacsPerturbation`) is false; see `STATEMENT.md`.
-/

open MeasureTheory
open scoped ENNReal

namespace Gacs

section Measurability

variable {X S : Type*} [MeasurableSpace S]

theorem measurable_coord (t : ℕ) (x : X) : Measurable (fun η : History X S => η t x) :=
  (measurable_pi_apply x).comp (measurable_pi_apply t)

theorem measurable_restrictBefore (t : ℕ) :
    Measurable (restrictBefore t : History X S → Fin t → X → S) :=
  Measurable.of_eval (fun u => measurable_pi_apply (u : ℕ))

/-- Events of `past t` are measurable and depend only on times `< t`. -/
theorem MeasurableSet.of_past {t : ℕ} {H : Set (History X S)} (h : MeasurableSet[past t] H) :
    MeasurableSet H ∧ DependsBefore t H := by
  obtain ⟨H', hH', rfl⟩ := h
  refine ⟨measurable_restrictBefore t hH', fun η η' hag hη => ?_⟩
  have : restrictBefore t η' = restrictBefore t η := by
    funext u
    exact (hag u u.2).symm
  simpa [Set.mem_preimage, this] using hη

/-- A measurable event depending only on times `< t` belongs to `past t`. -/
theorem measurableSet_past_of_dependsBefore {t : ℕ} {H : Set (History X S)}
    (hm : MeasurableSet H) (hd : DependsBefore t H) : MeasurableSet[past t] H := by
  rcases H.eq_empty_or_nonempty with rfl | ⟨η₀, -⟩
  · exact @MeasurableSet.empty _ (past t)
  · let ext : (Fin t → X → S) → History X S :=
      fun r u => if h : u < t then r ⟨u, h⟩ else η₀ u
    have hext : Measurable ext := by
      refine Measurable.of_eval (fun u => ?_)
      by_cases h : u < t
      · simp only [ext, h, dite_true]
        exact measurable_pi_apply _
      · simp only [ext, h, dite_false]
        exact measurable_const
    have hag : ∀ η : History X S, ∀ u < t, ext (restrictBefore t η) u = η u := by
      intro η u hu
      simp [ext, restrictBefore, hu]
    refine ⟨ext ⁻¹' H, hext hm, ?_⟩
    ext η
    constructor
    · intro h
      exact hd _ _ (hag η) h
    · intro h
      exact hd _ _ (fun u hu => (hag η u hu).symm) h

theorem measurableSet_past_iff {t : ℕ} {H : Set (History X S)} :
    MeasurableSet[past t] H ↔ MeasurableSet H ∧ DependsBefore t H :=
  ⟨MeasurableSet.of_past, fun h => measurableSet_past_of_dependsBefore h.1 h.2⟩

theorem measurableSet_past_succ {t : ℕ} {H : Set (History X S)} (h : MeasurableSet[past t] H) :
    MeasurableSet[past (t + 1)] H := by
  rw [measurableSet_past_iff] at h ⊢
  exact ⟨h.1, fun η η' hag => h.2 η η' (fun u hu => hag u (Nat.lt_succ_of_lt hu))⟩

end Measurability

variable {S : Type*} [MeasurableSpace S]

/-- The v1 condition implies the v2 condition (`past t ⊆ past (t+1)`). -/
theorem GacsPerturbationV1.toV2 {f : Rule S} {ε : ℝ≥0∞} {μ : Measure (History ℤ S)}
    (h : GacsPerturbationV1 f ε μ) : GacsPerturbation f ε μ :=
  fun t x₀ n I hI s H hH => h t x₀ n I hI s H (measurableSet_past_succ hH)

variable [MeasurableSingletonClass S] [Fintype S]

theorem measurable_ruleStep (f : Rule S) (t : ℕ) (x : ℤ) :
    Measurable (fun η : History ℤ S => f.step (η t) x) := by
  have h : Measurable (fun η : History ℤ S => (η t (x - 1), η t x, η t (x + 1))) :=
    (measurable_coord t _).prodMk ((measurable_coord t _).prodMk (measurable_coord t _))
  exact (measurable_of_countable (fun q : S × S × S => f q.1 q.2.1 q.2.2)).comp h

theorem measurableSet_violated (f : Rule S) (t : ℕ) (x : ℤ) :
    MeasurableSet {η : History ℤ S | (t, x) ∈ violSet f.step η} :=
  (measurableSet_eq_fun (measurable_coord (t + 1) x)
    (measurable_ruleStep f t x)).compl

omit [Fintype S] in
theorem measurableSet_cyl (t : ℕ) (W : Finset ℤ) (s : ℤ → S) : MeasurableSet (cyl t W s) := by
  have : cyl t W s = ⋂ x ∈ W, {η : History ℤ S | η t x = s x} := by
    ext η
    simp [cyl]
  rw [this]
  exact Finset.measurableSet_biInter W
    (fun x _ => measurable_coord t x (measurableSet_singleton (s x)))

/-- Removing the conditioning on the window: if `μ(V ∩ G ∩ C_s) ≤ c · μ(G ∩ C_s)` for every
assignment `s` of states to the window at time `t`, then `μ(V ∩ G) ≤ c · μ(G)`. -/
theorem measure_inter_le_of_cyl {μ : Measure (History ℤ S)} (t : ℕ) (W : Finset ℤ)
    (V G : Set (History ℤ S)) (c : ℝ≥0∞)
    (h : ∀ s : ℤ → S, μ (V ∩ (G ∩ cyl t W s)) ≤ c * μ (G ∩ cyl t W s)) :
    μ (V ∩ G) ≤ c * μ G := by
  classical
  let R : History ℤ S → (W → S) := fun η x => η t x
  have hRm : Measurable R := Measurable.of_eval (fun x => measurable_coord t (x : ℤ))
  have hR : ∀ v, MeasurableSet (R ⁻¹' {v}) := fun v => hRm (measurableSet_singleton v)
  have hfib : ∀ v, μ (V ∩ (G ∩ R ⁻¹' {v})) ≤ c * μ (G ∩ R ⁻¹' {v}) := by
    intro v
    by_cases hv : ∃ η, R η = v
    · obtain ⟨η₀, rfl⟩ := hv
      have : R ⁻¹' {R η₀} = cyl t W (η₀ t) := by
        ext η
        simp [R, cyl, funext_iff]
      rw [this]
      exact h _
    · have : R ⁻¹' {v} = ∅ := by
        ext η
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        exact fun hη => hv ⟨η, hη⟩
      simp [this]
  have hsum : ∑ v, μ (G ∩ R ⁻¹' {v}) = μ G := by
    have h1 : ∀ v, μ (G ∩ R ⁻¹' {v}) = μ.restrict G (R ⁻¹' {v}) := fun v => by
      rw [Measure.restrict_apply (hR v), Set.inter_comm]
    simp_rw [h1]
    rw [sum_measure_preimage_singleton Finset.univ (fun v _ => hR v)]
    simp
  calc μ (V ∩ G) ≤ μ (⋃ v, V ∩ (G ∩ R ⁻¹' {v})) :=
        measure_mono (fun η hη => Set.mem_iUnion.2 ⟨R η, hη.1, hη.2, rfl⟩)
    _ ≤ ∑ v, μ (V ∩ (G ∩ R ⁻¹' {v})) := measure_iUnion_fintype_le μ _
    _ ≤ ∑ v, c * μ (G ∩ R ⁻¹' {v}) := Finset.sum_le_sum (fun v _ => hfib v)
    _ = c * μ G := by rw [← Finset.mul_sum, hsum]

/-- Every finite set of integers lies strictly inside some window, in the sense required by
`GacsPerturbation`. -/
theorem exists_window (J : Finset ℤ) : ∃ (x₀ : ℤ) (n : ℕ), ∀ x ∈ J, x₀ < x ∧ x < x₀ + n := by
  refine ⟨-((J.sup Int.natAbs + 1 : ℕ) : ℤ), 2 * (J.sup Int.natAbs + 1), fun x hx => ?_⟩
  have h1 : x.natAbs ≤ J.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hx
  have h2 : x ≤ (x.natAbs : ℤ) := Int.le_natAbs
  have h3 : -x ≤ ((-x).natAbs : ℤ) := Int.le_natAbs
  rw [Int.natAbs_neg] at h3
  push_cast
  omega

variable {f : Rule S} {ε : ℝ≥0∞} {μ : Measure (History ℤ S)}

/-- **Same-time product bound.** Under Gács's perturbation (v2 form), for every time `t` and
every finite set `I` of sites, the probability that the updates `(t, x)`, `x ∈ I`, are all
violated is at most `ε ^ |I|`. -/
theorem GacsPerturbation.sameTime [IsProbabilityMeasure μ] (h : GacsPerturbation f ε μ) (t : ℕ)
    (I : Finset ℤ) : μ (faultyAt f t I) ≤ ε ^ I.card := by
  obtain ⟨x₀, n, hw⟩ := exists_window I
  have := measure_inter_le_of_cyl (μ := μ) t (window x₀ n) (faultyAt f t I) Set.univ
    (ε ^ I.card) (fun s => h t x₀ n I hw s Set.univ (@MeasurableSet.univ _ (past t)))
  simpa using this

/-- One time step of the induction: conditionally on any set `A₀` of earlier updates being all
violated, the updates `(T, x)`, `x ∈ I`, are all violated with probability at most `ε ^ |I|`. -/
theorem GacsPerturbation.step (h : GacsPerturbation f ε μ) (T : ℕ) (I : Finset ℤ)
    (A₀ : Finset (ℕ × ℤ)) (hA : ∀ p ∈ A₀, p.1 < T) :
    μ (faultyAt f T I ∩ {η | ∀ p ∈ A₀, p ∈ violSet f.step η}) ≤
      ε ^ I.card * μ {η | ∀ p ∈ A₀, p ∈ violSet f.step η} := by
  classical
  obtain ⟨x₀, n, hw⟩ := exists_window (I ∪ A₀.image Prod.snd)
  refine measure_inter_le_of_cyl T (window x₀ n) _ _ _ (fun s => ?_)
  -- On the cylinder, "all updates of `A₀` are violated" agrees with the following event `H`,
  -- in which the time-`T` states have been replaced by the prescribed values `s`.
  let H : Set (History ℤ S) := {η | ∀ p ∈ A₀,
    if p.1 + 1 = T then s p.2 ≠ f.step (η p.1) p.2 else p ∈ violSet f.step η}
  have hHm : MeasurableSet H := by
    have : H = ⋂ p ∈ A₀, {η : History ℤ S |
        if p.1 + 1 = T then s p.2 ≠ f.step (η p.1) p.2 else p ∈ violSet f.step η} := by
      ext η
      simp [H]
    rw [this]
    refine Finset.measurableSet_biInter A₀ (fun p _ => ?_)
    by_cases hp : p.1 + 1 = T
    · simp only [ite_eq_left hp]
      exact (measurableSet_eq_fun measurable_const
        (measurable_ruleStep f p.1 p.2)).compl
    · simp only [ite_eq_right hp]
      exact measurableSet_violated f p.1 p.2
  have hHd : DependsBefore T H := by
    intro η η' hag hη p hp
    have h1 := hη p hp
    have e1 : η p.1 = η' p.1 := hag _ (hA p hp)
    by_cases hT : p.1 + 1 = T
    · rw [ite_eq_left hT] at h1 ⊢
      rw [← e1]
      exact h1
    · rw [ite_eq_right hT] at h1 ⊢
      have e2 : η (p.1 + 1) = η' (p.1 + 1) := hag _ (by have := hA p hp; omega)
      show η' (p.1 + 1) p.2 ≠ f.step (η' p.1) p.2
      rw [← e1, ← e2]
      exact h1
  have heq : {η | ∀ p ∈ A₀, p ∈ violSet f.step η} ∩ cyl T (window x₀ n) s =
      H ∩ cyl T (window x₀ n) s := by
    ext η
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, H, and_congr_left_iff]
    intro hc
    refine forall₂_congr (fun p hp => ?_)
    by_cases hT : p.1 + 1 = T
    · rw [ite_eq_left hT]
      have hmem : p.2 ∈ window x₀ n := by
        have := hw p.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
        exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have hs : η (p.1 + 1) p.2 = s p.2 := by
        rw [hT]
        exact hc p.2 hmem
      show η (p.1 + 1) p.2 ≠ f.step (η p.1) p.2 ↔ _
      rw [hs]
    · rw [ite_eq_right hT]
  rw [heq]
  exact h T x₀ n I (fun x hx => hw x (Finset.mem_union_left _ hx)) s H
    (measurableSet_past_of_dependsBefore hHm hHd)

/-- **Gács's perturbation implies Toom's product bound.** If `μ` is a probability measure on
histories satisfying Gács's `ε`-perturbation condition (v2 elementary form) for the rule `f`,
then for every finite set `A` of updates the probability that all of them are violated is at
most `ε ^ |A|`. -/
theorem GacsPerturbation.productBounded [IsProbabilityMeasure μ] (h : GacsPerturbation f ε μ) :
    ProductBounded (fun _ => f.step) ε μ := by
  classical
  have key : ∀ (T : ℕ) (A : Finset (ℕ × ℤ)), (∀ p ∈ A, p.1 < T) →
      μ {η | ∀ p ∈ A, p ∈ violSet f.step η} ≤ ε ^ A.card := by
    intro T
    induction T with
    | zero =>
      intro A hA
      have : A = ∅ := Finset.eq_empty_of_forall_notMem (fun p hp => by simpa using hA p hp)
      subst this
      simp
    | succ T ih =>
      intro A hA
      set A₁ := A.filter (fun p => p.1 = T) with hA₁
      set A₀ := A.filter (fun p => ¬p.1 = T) with hA₀
      set I := A₁.image Prod.snd with hI
      have hcard : I.card = A₁.card := by
        refine Finset.card_image_of_injOn (fun p hp q hq hpq => ?_)
        have hp' := (Finset.mem_filter.1 hp).2
        have hq' := (Finset.mem_filter.1 hq).2
        exact Prod.ext (hp'.trans hq'.symm) hpq
      have hsplit : {η | ∀ p ∈ A, p ∈ violSet f.step η} =
          faultyAt f T I ∩ {η | ∀ p ∈ A₀, p ∈ violSet f.step η} := by
        ext η
        simp only [faultyAt, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · intro hη
          refine ⟨fun x hx => ?_, fun p hp => hη p (Finset.mem_filter.1 hp).1⟩
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
          have hp' := Finset.mem_filter.1 hp
          have := hη p hp'.1
          rw [← hp'.2]
          exact this
        · rintro ⟨h1, h0⟩ p hp
          by_cases hT : p.1 = T
          · have := h1 p.2 (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hp, hT⟩))
            rw [← hT] at this
            exact this
          · exact h0 p (Finset.mem_filter.2 ⟨hp, hT⟩)
      have hlt : ∀ p ∈ A₀, p.1 < T := by
        intro p hp
        have hp' := Finset.mem_filter.1 hp
        have := hA p hp'.1
        have := hp'.2
        omega
      rw [hsplit]
      calc μ (faultyAt f T I ∩ {η | ∀ p ∈ A₀, p ∈ violSet f.step η})
          ≤ ε ^ I.card * μ {η | ∀ p ∈ A₀, p ∈ violSet f.step η} := h.step T I A₀ hlt
        _ ≤ ε ^ I.card * ε ^ A₀.card := by
            gcongr
            exact ih A₀ hlt
        _ = ε ^ A.card := by
            rw [← pow_add, hcard, Finset.card_filter_add_card_filter_not]
  intro A
  exact key (A.sup Prod.fst + 1) A
    (fun p hp => Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hp))

/-- The v1 condition also implies the product bound. -/
theorem GacsPerturbationV1.productBounded [IsProbabilityMeasure μ]
    (h : GacsPerturbationV1 f ε μ) : ProductBounded (fun _ => f.step) ε μ :=
  h.toV2.productBounded

/-- **Non-vacuity.** The fault-free history from any initial configuration, as a Dirac measure,
is a trajectory of the `ε`-perturbation (v1 form, hence also v2) for every `ε`. -/
theorem gacsPerturbationV1_dirac_detHistory (f : Rule S) (ε : ℝ≥0∞) (ξ : ℤ → S) :
    GacsPerturbationV1 f ε (Measure.dirac (detHistory f ξ)) := by
  intro t x₀ n I _ s H _
  rcases I.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp [faultyAt]
  · have h0 : Measure.dirac (detHistory f ξ) {η | (t, x) ∈ violSet f.step η} = 0 := by
      rw [Measure.dirac_apply' _ (measurableSet_violated f t x)]
      simp [violSet, violSetT, detHistory]
    have hsub : faultyAt f t I ∩ (H ∩ cyl t (window x₀ n) s) ⊆
        {η | (t, x) ∈ violSet f.step η} := fun η hη => hη.1 x hx
    exact (measure_mono hsub).trans (h0.le.trans zero_le)

end Gacs
