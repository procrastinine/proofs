import Gacs.Statements

/-!
# From finite windows to the full conditional error bound

For the natural filtration, a finite alphabet and a finite measure,
the two formulations of Gács's conditional hypothesis coincide.
Approximate a past event by an event in finitely many columns,
then fix the current input symbols in one larger window.
-/

open MeasureTheory MeasurableSpace
open scoped ENNReal symmDiff

namespace Gacs

variable {S : Type*} [MeasurableSpace S]

section Columns

variable {ι : Type*}

/-- Events depending on only finitely many spatial columns. -/
def columnEvents (ι S : Type*) [MeasurableSpace S] : Set (Set (ι → ℤ → S)) :=
  {A | MeasurableSet A ∧ ∃ W : Finset ℤ, ∀ u v : ι → ℤ → S,
    (∀ t, ∀ x ∈ W, u t x = v t x) → (u ∈ A ↔ v ∈ A)}

theorem isSetRing_columnEvents : IsSetRing (columnEvents ι S) := by
  constructor
  · exact ⟨MeasurableSet.empty, ∅, fun _ _ _ => Iff.rfl⟩
  · rintro A B ⟨ha, U, hu⟩ ⟨hb, V, hv⟩
    exact ⟨ha.union hb, U ∪ V, fun u v huv =>
      or_congr (hu u v fun t x hx => huv t x (Finset.mem_union_left _ hx))
        (hv u v fun t x hx => huv t x (Finset.mem_union_right _ hx))⟩
  · rintro A B ⟨ha, U, hu⟩ ⟨hb, V, hv⟩
    exact ⟨ha.diff hb, U ∪ V, fun u v huv =>
      and_congr (hu u v fun t x hx => huv t x (Finset.mem_union_left _ hx))
        (not_congr (hv u v fun t x hx => huv t x (Finset.mem_union_right _ hx)))⟩

theorem generateFrom_columnEvents :
    (inferInstance : MeasurableSpace (ι → ℤ → S)) = generateFrom (columnEvents ι S) := by
  refine le_antisymm ?_ (generateFrom_le ?_)
  swap
  · exact fun _ h => h.1
  have hm : Measurable[generateFrom (columnEvents ι S)] (id : (ι → ℤ → S) → (ι → ℤ → S)) := by
    refine @Measurable.of_eval _ _ _ (generateFrom (columnEvents ι S)) _ _ fun t =>
      @Measurable.of_eval _ _ _ (generateFrom (columnEvents ι S)) _ _ fun x => ?_
    intro A ha
    refine measurableSet_generateFrom ⟨((measurable_pi_apply x).comp (measurable_pi_apply t)) ha,
      {x}, fun u v h => ?_⟩
    change u t x ∈ A ↔ v t x ∈ A
    rw [h t x (by simp)]
  exact fun A ha => hm ha

theorem approximate_columns (μ : Measure (ι → ℤ → S)) [IsFiniteMeasure μ]
    {A : Set (ι → ℤ → S)} (ha : MeasurableSet A) {δ : ℝ≥0∞} (hd : 0 < δ) :
    ∃ B ∈ columnEvents ι S, μ (B ∆ A) < δ := by
  apply exists_measure_symmDiff_lt_of_generateFrom_isSetRing isSetRing_columnEvents _
    generateFrom_columnEvents ha hd
  refine ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr ?_, by simp⟩
  exact ⟨MeasurableSet.univ, ∅, fun _ _ _ => Iff.rfl⟩

end Columns

variable [MeasurableSingletonClass S] [Fintype S]
  {f : Rule S} {ε : ℝ≥0∞} {μ : Measure (History ℤ S)}

/-- Conditioning on finitely many columns of the entire past through time `t`. -/
theorem GacsPerturbation.columns (h : GacsPerturbation f ε μ) (t : ℕ) (I : Finset ℤ)
    {A : Set (Fin (t+1) → ℤ → S)} (ha : A ∈ columnEvents _ _) :
    μ (faultyAt f t I ∩ restrictBefore (t+1) ⁻¹' A) ≤
      ε ^ I.card * μ (restrictBefore (t+1) ⁻¹' A) := by
  obtain ⟨hma, U, hu⟩ := ha
  obtain ⟨x₀, n, hw⟩ := exists_window (I ∪ U)
  apply measure_inter_le_of_cyl t (window x₀ n)
  intro s
  let R : History ℤ S → Fin (t+1) → ℤ → S := fun η k =>
    if k.val < t then η k else s
  have hr : Measurable R := by
    refine Measurable.of_eval fun k => ?_
    by_cases hk : k.val < t
    · simp only [R, ite_eq_left hk]
      exact measurable_pi_apply k.val
    · simp only [R, ite_eq_right hk]
      exact measurable_const
  have hp : MeasurableSet[past t] (R ⁻¹' A) := by
    apply measurableSet_past_of_dependsBefore (hr hma)
    intro η ν hην hη
    have he : R ν = R η := by
      funext k
      simp only [R]
      split
      · exact (hην _ (by assumption)).symm
      · rfl
    exact (show R ν ∈ A by rw [he]; exact hη)
  have he : restrictBefore (t+1) ⁻¹' A ∩ cyl t (window x₀ n) s =
      R ⁻¹' A ∩ cyl t (window x₀ n) s := by
    ext η
    by_cases hc : η ∈ cyl t (window x₀ n) s
    · simp only [Set.mem_inter_iff, Set.mem_preimage, hc, and_true]
      apply hu
      intro k x hx
      simp only [R, restrictBefore]
      split
      · rfl
      · have hkt : k.val = t := by omega
        rw [hkt]
        have hi := hw x (Finset.mem_union_right I hx)
        exact hc x (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    · simp [hc]
  rw [he]
  exact h t x₀ n I (fun x hx => hw x (Finset.mem_union_left _ hx)) s _ hp


/-- Given the full past through the input time, any finite set of
simultaneous faults costs one factor per distinct site. -/
theorem GacsPerturbation.fullPast [IsFiniteMeasure μ] (h : GacsPerturbation f ε μ)
    (t : ℕ) (I : Finset ℤ) {H : Set (History ℤ S)} (hH : MeasurableSet[past (t+1)] H) :
    μ (faultyAt f t I ∩ H) ≤ ε ^ I.card * μ H := by
  by_cases he : ε ^ I.card ≤ 1
  swap
  · exact (measure_mono Set.inter_subset_right).trans
      (le_mul_of_one_le_left zero_le (le_of_not_ge he))
  obtain ⟨A, ha, rfl⟩ := hH
  let R := restrictBefore (S := S) (X := ℤ) (t+1)
  apply ENNReal.le_of_forall_pos_le_add
  intro δ hδ _
  have hd : (0 : ℝ≥0∞) < δ := by exact_mod_cast hδ
  obtain ⟨B, hb, hdiff⟩ := approximate_columns (μ.map R) ha (ENNReal.half_pos hd.ne')
  rw [Measure.map_apply (measurable_restrictBefore _) (hb.1.symmDiff ha),
    Set.preimage_symmDiff] at hdiff
  let D := (R ⁻¹' B) ∆ (R ⁻¹' A)
  have hsmall : μ D ≤ δ / 2 := hdiff.le
  have hs : μ (R ⁻¹' B) ≤ μ (R ⁻¹' A) + δ / 2 := by
    have hsub : R ⁻¹' B ⊆ R ⁻¹' A ∪ D := by
      intro η hη
      by_cases hu : η ∈ R ⁻¹' A
      · exact Or.inl hu
      · exact Or.inr (Or.inl ⟨hη, hu⟩)
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl hsmall))
  have hsub : faultyAt f t I ∩ (R ⁻¹' A) ⊆ (faultyAt f t I ∩ (R ⁻¹' B)) ∪ D := by
    rintro η ⟨hf, hη⟩
    by_cases hu : η ∈ R ⁻¹' B
    · exact Or.inl ⟨hf, hu⟩
    · exact Or.inr (Or.inr ⟨hη, hu⟩)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  calc
    _ ≤ ε ^ I.card * (μ (R ⁻¹' A) + δ / 2) + δ / 2 :=
      add_le_add ((h.columns t I hb).trans (mul_le_mul_right hs _)) hsmall
    _ ≤ ε ^ I.card * μ (R ⁻¹' A) + δ / 2 + δ / 2 := by
      rw [mul_add]
      exact add_le_add (add_le_add le_rfl (mul_le_of_le_one_left zero_le he)) le_rfl
    _ = _ := by rw [add_assoc, ENNReal.add_halves]

theorem GacsPerturbation.toV1 [IsFiniteMeasure μ] (h : GacsPerturbation f ε μ) :
    GacsPerturbationV1 f ε μ := by
  intro t x n I _ s H hH
  apply h.fullPast
  have hc : MeasurableSet[past (t+1)] (cyl t (window x n) s) := by
    apply measurableSet_past_of_dependsBefore (measurableSet_cyl _ _ _)
    intro η ν hην hη u hu
    rw [← hην t (by omega)]
    exact hη u hu
  exact @MeasurableSet.inter _ (past (t+1)) _ _ hH hc

theorem gacsPerturbation_iff_v1 [IsFiniteMeasure μ] :
    GacsPerturbation f ε μ ↔ GacsPerturbationV1 f ε μ :=
  ⟨GacsPerturbation.toV1, GacsPerturbationV1.toV2⟩

theorem RemembersV1.toV2 {V : Type*} {F : S → V} (h : RemembersV1 f F) :
    Remembers f F := by
  obtain ⟨ε, hp, hr⟩ := h
  refine ⟨ε, hp, fun v => ?_⟩
  obtain ⟨ξ, hξ⟩ := hr v
  exact ⟨ξ, fun μ hp hg h0 => hξ μ hp hg.toV1 h0⟩

theorem GacsTheoremV1.toV2 (h : GacsTheoremV1) : GacsTheorem := by
  obtain ⟨n, f, F, hr⟩ := h
  exact ⟨n, f, F, hr.toV2⟩

end Gacs
