import Gacs.PCALaw
import Gacs.Registers

/-!
# From a reliable field to a counterexample to positive rates

The conclusion is an implication. The existence of a remembering rule, or alternatively
the existence of the two stable trajectories of Gács (1986), is its explicit premise.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Gacs

section Noise

variable {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]

/-- Output the given symbol with probability `1-p`, and otherwise a uniform symbol. -/
noncomputable def noisySymbol (a : S) (p : ℝ) (hp : 0 < p) (h1 : p ≤ 1) : PMF S :=
  PMF.ofFintype (fun b => ENNReal.ofReal ((if a = b then 1-p else 0) + p / Fintype.card S))
    (by
      have hc : 0 < (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos
      rw [← ENNReal.ofReal_sum_of_nonneg]
      · rw [Finset.sum_add_distrib, Fintype.sum_ite_eq a (fun _ => 1-p),
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_div_cancel₀ _ hc.ne', sub_add_cancel, ENNReal.ofReal_one]
      · intro b _
        exact add_nonneg (by split <;> linarith) (by positivity))

theorem noisySymbol_pos (a b : S) {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1) :
    noisySymbol a p hp h1 b ≠ 0 := by
  have hc : 0 < (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold noisySymbol
  rw [PMF.ofFintype_apply]
  exact (ENNReal.ofReal_pos.mpr (add_pos_of_nonneg_of_pos
    (by split <;> linarith) (by positivity))).ne'

theorem noisySymbol_error (a : S) {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1) :
    1 - noisySymbol a p hp h1 a ≤ ENNReal.ofReal p := by
  unfold noisySymbol
  rw [PMF.ofFintype_apply, ite_eq_left rfl, tsub_le_iff_right,
    ← ENNReal.ofReal_add hp.le (by exact add_nonneg (by linarith) (by positivity)),
    ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  have : 0 ≤ p / Fintype.card S := by positivity
  linarith

omit [DecidableEq S] in
/-- Perturb any rule by a uniform draw with a sufficiently small positive probability. -/
theorem exists_noisy (f : Rule S) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : TransitionMatrix S, Noisy P ∧
      ∀ a b c, 1 - P a b c (f a b c) ≤ ENNReal.ofReal ε := by
  classical
  let p := min ε 1
  have hp : 0 < p := lt_min hε zero_lt_one
  have h1 : p ≤ 1 := min_le_right _ _
  exact ⟨fun a b c => noisySymbol (f a b c) p hp h1, fun _ _ _ _ => noisySymbol_pos _ _ hp h1,
    fun _ _ _ => (noisySymbol_error _ hp h1).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))⟩

end Noise

section Observation

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Express a single-site test of a field as a sum of cylinder probabilities. -/
theorem measure_field (F : S → Bool) (b : Bool)
    (μ : Measure (History ℤ S)) [IsProbabilityMeasure μ] (t : ℕ) (x : ℤ) :
    μ.real {η | F (η t x) = b} =
      ∑ a ∈ Finset.univ.filter (fun a => F a = b), μ.real (cyl t {x} (fun _ => a)) := by
  let U := fun a : S => cyl t {x} (fun _ => a)
  let I := Finset.univ.filter (fun a => F a = b)
  have he : {η : History ℤ S | F (η t x) = b} = ⋃ a ∈ I, U a := by
    ext η
    simp [I, U, cyl]
  have hd : (I : Set S).PairwiseDisjoint U := by
    intro a _ c _ hne
    apply Set.disjoint_left.mpr
    intro η hη hη'
    exact hne ((hη x (by simp)).symm.trans (hη' x (by simp)))
  rw [he]
  exact measureReal_biUnion_finset hd (fun a _ => measurableSet_cyl _ _ _)

theorem Ergodic.field {P : TransitionMatrix S} (h : Ergodic P)
    (μ ν : Measure (History ℤ S)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : IsPCATrajectory P μ) (hn : IsPCATrajectory P ν)
    (F : S → Bool) (b : Bool) (x : ℤ) :
    Tendsto (fun t : ℕ => μ.real {η | F (η t x) = b} - ν.real {η | F (η t x) = b})
      atTop (𝓝 0) := by
  simp only [measure_field, ← Finset.sum_sub_distrib]
  have ht := tendsto_finsetSum (Finset.univ.filter (fun a => F a = b))
    (fun a _ => h μ ν inferInstance inferInstance hm hn {x} (fun _ => a))
  simpa only [Finset.sum_const_zero, measureReal_def] using ht

theorem not_ergodic_of_field {P : TransitionMatrix S}
    (μ ν : Measure (History ℤ S)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : IsPCATrajectory P μ) (hn : IsPCATrajectory P ν)
    (F : S → Bool) (x : ℤ)
    (hμ : ∀ t, 2 / 3 < μ {η | F (η t x) = false})
    (hν : ∀ t, 2 / 3 < ν {η | F (η t x) = true}) : ¬Ergodic P := by
  intro he
  have ht := he.field μ ν hm hn F false x
  have hl : (1 : ℝ) / 3 ≤ 0 := by
    apply ge_of_tendsto ht
    filter_upwards with t
    have h1 : (2 : ℝ) / 3 < μ.real {η | F (η t x) = false} := by
      have h := (ENNReal.toReal_lt_toReal (by finiteness) (measure_ne_top _ _)).mpr (hμ t)
      simpa [measureReal_def] using h
    have h2 : (2 : ℝ) / 3 < ν.real {η | F (η t x) = true} := by
      have h := (ENNReal.toReal_lt_toReal (by finiteness) (measure_ne_top _ _)).mpr (hν t)
      simpa [measureReal_def] using h
    have hmeas : MeasurableSet {η : History ℤ S | F (η t x) = true} :=
      ((measurable_of_countable F).comp (measurable_coord t x)) (measurableSet_singleton true)
    have hcmp : {η : History ℤ S | F (η t x) = false} = {η | F (η t x) = true}ᶜ := by
      ext η
      simp
    rw [hcmp, measureReal_compl (μ := ν) hmeas, probReal_univ, ← hcmp]
    linarith
  norm_num at hl

end Observation

/-- A reliably remembered field gives a nonergodic PCA with strictly positive rates,
using the v1 form of the perturbation hypothesis. -/
theorem RemembersV1.noisy_not_ergodic {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {f : Rule S} {F : S → Bool} (hr : RemembersV1 f F) :
    ∃ P : TransitionMatrix S, Noisy P ∧ ¬Ergodic P := by
  classical
  obtain ⟨ε, hε, h⟩ := hr
  obtain ⟨ξ, hξ⟩ := h false
  obtain ⟨ψ, hψ⟩ := h true
  let : Nonempty S := ⟨ξ 0⟩
  obtain ⟨P, hn, herr⟩ := exists_noisy f hε
  refine ⟨P, hn, ?_⟩
  exact not_ergodic_of_field _ _ (PCA.trajectory P (Measure.dirac ξ))
    (PCA.trajectory P (Measure.dirac ψ)) F 0
    (hξ _ inferInstance (PCA.perturbation _ _ herr) (PCA.starts _ _) 0)
    (hψ _ inferInstance (PCA.perturbation _ _ herr) (PCA.starts _ _) 0)

theorem GacsTheoremV1.refutes (h : GacsTheoremV1) : ¬PositiveRatesConjecture := by
  obtain ⟨n, f, F, hr⟩ := h
  obtain ⟨P, hp, hn⟩ := hr.noisy_not_ergodic
  exact fun g => hn (g n P hp)

/-- The implication named in `Gacs.Statements`. -/
theorem gacs_refutes_positive_rates : GacsRefutesPositiveRates :=
  fun h => h.toV1.refutes

theorem Gacs1986Theorem.refutes (h : Gacs1986Theorem) : ¬PositiveRatesConjecture :=
  gacs_refutes_positive_rates h.remembers

end Gacs
