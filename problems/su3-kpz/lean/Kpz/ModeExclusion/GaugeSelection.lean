import Kpz.Profile.ScatterGaugeTimeSamples

/-!
# Choosing one list for an unbounded sequence of arc partitions

The list distribution is fixed before the lattice scale and the arc
partition are chosen. Two applications of Fatou's lemma retain a
single list at arbitrarily fine partitions, and for arbitrarily fine
lattices at each such partition. The exceptional sets may depend on
both parameters.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal

namespace Kpz.Profile.Gauge

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private lemma lower_cost (g : ℕ → X → ℝ≥0∞) {D : ℝ≥0∞}
    (hm : ∀ i, AEMeasurable (g i) μ)
    (hb : ∀ i, (∫⁻ x, g i x ∂μ) ≤ D) :
    (∫⁻ x, liminf (fun i => g i x) atTop ∂μ) ≤ D :=
  (lintegral_liminf_le' hm).trans (le_trans (liminf_le_limsup (u:=fun i => ∫⁻ x, g i x ∂μ) (f:=atTop))
    (limsup_le_of_le (h:=.of_forall hb)))

theorem select_mesh (g : ℕ → ℝ → X → ℝ) (Q : ℕ → ℝ → X → Prop) {D B : ℝ}
    (hb : 0 < B) (hd : D < B)
    (h : ∀ i, ∀ᶠ N in atTop, Integrable (g i N) μ ∧
      (∫ x, g i N x ∂μ) ≤ D ∧ ∀ᵐ x ∂μ, 0 ≤ g i N x ∧ Q i N x) :
    ∃ x : X, ∃ᶠ i in atTop, ∃ᶠ N in atTop, g i N x < B ∧ Q i N x := by
  have hN (i j : ℕ) := ((eventually_ge_atTop (j:ℝ)).and (h i)).exists
  choose N hn hi hc hq using hN
  let f (i j : ℕ) (x : X) := ENNReal.ofReal (g i (N i j) x)
  let F (i : ℕ) (x : X) := liminf (fun j => f i j x) atTop
  have hm (i j : ℕ) : AEMeasurable (f i j) μ := (hi i j).aemeasurable.ennreal_ofReal
  have hF (i : ℕ) : AEMeasurable (F i) μ := AEMeasurable.liminf (hm i)
  have h₁ (i : ℕ) : (∫⁻ x, F i x ∂μ) ≤ ENNReal.ofReal D := by
    apply lower_cost _ (hm i)
    intro j
    rw [← ofReal_integral_eq_lintegral_ofReal (hi i j) ((hq i j).mono fun _ h => h.1)]
    exact ENNReal.ofReal_le_ofReal (hc i j)
  have h₂ := lower_cost _ hF h₁
  have he : ∀ᵐ x ∂μ, ∀ i j, Q i (N i j) x :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => (hq i j).mono fun _ h => h.2
  obtain ⟨x,hx,hx'⟩ := exists_notMem_null_le_lintegral
    (AEMeasurable.liminf hF) (ae_iff.mp he)
  have ht := lt_of_le_of_lt (hx'.trans h₂) ((ENNReal.ofReal_lt_ofReal_iff hb).mpr hd)
  refine ⟨x,(frequently_lt_of_liminf_lt (h:=ht)).mono fun i h => ?_⟩
  have hs : ∃ᶠ j in atTop, f i j x < ENNReal.ofReal B :=
    frequently_lt_of_liminf_lt (h:=h)
  rw [frequently_atTop]
  intro a
  obtain ⟨j,hj,hj'⟩ := (hs.and_eventually (tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop a))).exists
  exact ⟨N i j,hj'.trans (hn i j),(ENNReal.ofReal_lt_ofReal_iff hb).mp hj,
    (not_not.mp hx) i j⟩

end Kpz.Profile.Gauge
