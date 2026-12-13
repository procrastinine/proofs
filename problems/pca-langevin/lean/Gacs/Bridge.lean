import Gacs.Gauge
import Gacs.Monotone
import Gacs.ProductBound

/-!
# Measure-level forms of the gauge and domination lemmas

* `productBounded_map_gauge_iff`: the law of a history of "`F` then negate at selected steps"
  satisfies Toom's product bound iff the law of the gauge-transformed history satisfies it for
  plain `F`.
* `measure_false_le_lowHistory`: under any law that starts all-`true` almost surely, the
  probability of seeing `false` at a space-time point is at most the probability that the
  history with the same violation set and all faults writing `false` is `false` there.
-/

open MeasureTheory
open scoped ENNReal

namespace Gacs

variable {X : Type*}

theorem measurable_gauge (s : ℕ → Bool) :
    Measurable (gauge s : History X Bool → History X Bool) :=
  Measurable.of_eval (fun t => Measurable.of_eval (fun x =>
    (measurable_of_countable (fun b : Bool => xor b (gaugeBit s t))).comp
      (measurable_coord t x)))

/-- The gauge transformation as a measurable equivalence (it is an involution). -/
def gaugeEquiv (s : ℕ → Bool) : History X Bool ≃ᵐ History X Bool where
  toEquiv := ⟨gauge s, gauge s, gauge_gauge s, gauge_gauge s⟩
  measurable_toFun := measurable_gauge s
  measurable_invFun := measurable_gauge s

/-- **π-gauge lemma, measure form.** For a step `F` commuting with global negation, `μ` satisfies
the product bound for "`F` then negate at the steps selected by `s`" iff the push-forward of `μ`
under the gauge transformation satisfies it for plain `F`. -/
theorem productBounded_map_gauge_iff {F : Step X Bool} (hF : NegEquivariant F) (s : ℕ → Bool)
    (ε : ℝ≥0∞) (μ : Measure (History X Bool)) :
    ProductBounded (fun _ => F) ε (μ.map (gauge s)) ↔ ProductBounded (flipStep s F) ε μ := by
  have key : ∀ A : Finset (ℕ × X),
      μ.map (gauge s) {η | ∀ p ∈ A, p ∈ violSetT (fun _ => F) η} =
        μ {η | ∀ p ∈ A, p ∈ violSetT (flipStep s F) η} := by
    intro A
    have h1 : μ.map (gauge s) {η | ∀ p ∈ A, p ∈ violSetT (fun _ => F) η} =
        μ (gauge s ⁻¹' {η | ∀ p ∈ A, p ∈ violSetT (fun _ => F) η}) :=
      (gaugeEquiv s).map_apply _
    rw [h1]
    congr 1
    ext η
    have h2 : violSetT (fun _ => F) (gauge s η) = violSetT (flipStep s F) η :=
      violSet_gauge hF s η
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, h2]
  exact forall_congr' (fun A => by rw [key A])

/-- **Pointwise domination, measure form.** -/
theorem measure_false_le_lowHistory {F : Step X Bool} (hF : Monotone F)
    (μ : Measure (History X Bool)) (h0 : ∀ᵐ η ∂μ, η 0 = fun _ => true) (t : ℕ) (x : X) :
    μ {η | η t x = false} ≤ μ {η | lowHistory F (violSet F η) t x = false} := by
  refine measure_mono_ae ?_
  filter_upwards [h0] with η hη
  intro hf
  have hf' : η t x = false := hf
  have hle := lowHistory_violSet_le hF (fun y => congrFun hη y) t x
  rw [hf'] at hle
  show lowHistory F (violSet F η) t x = false
  cases h : lowHistory F (violSet F η) t x
  · rfl
  · rw [h] at hle
    exact absurd hle (by decide)

/-- Domination, measure form, for NEC majority. -/
theorem nec_measure_false_le_lowHistory (μ : Measure (History (ℤ × ℤ) Bool))
    (h0 : ∀ᵐ η ∂μ, η 0 = fun _ => true) (t : ℕ) (i : ℤ × ℤ) :
    μ {η | η t i = false} ≤ μ {η | lowHistory necStep (violSet necStep η) t i = false} :=
  measure_false_le_lowHistory necStep_monotone μ h0 t i

end Gacs
