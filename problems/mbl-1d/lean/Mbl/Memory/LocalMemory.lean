module

public import Mbl.Memory.ProductField
public import Mbl.Memory.ProductRecursion

/-!
# Spin memory in a general finite product system

This is the local finite-time theorem for arbitrary complex Hermitian
interactions. A measurable exceptional event in the diagonal fields is
chosen before either the interaction or the observable. Outside it, all
admissible choices have a local approximately conserved copy and the
resulting memory bounds. No quantum level-spacing estimate is used.

-/

@[expose] public section

noncomputable section

namespace Mbl.Memory

open Matrix
open scoped Matrix.Norms.L2Operator

open Ising

namespace ProductSystem

open MeasureTheory Mbl.Probability
open scoped ENNReal

variable {I : Type*} [DecidableEq I] [Fintype I]
    {σ : I → Type*} [∀ i, Fintype (σ i)] [∀ i, Nonempty (σ i)]
    {S T : ℕ → Finset I} {m : ℕ} {M δ a κ : ℝ}
    {D W z : Config σ → ℝ} {v : (i : I) → σ i → ℝ}
    {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ]
    {Q : ℝ → ℝ≥0∞} {q : ℕ}

omit [DecidableEq I] [∀ i, Nonempty (σ i)] in
theorem gap_measurable (W : Config σ → ℝ) (v : (i : I) → σ i → ℝ)
    (U : Finset I) (δ : ℝ) : MeasurableSet {h | Gap (energy W v h) U δ} := by
  simp only [Gap, Set.ofPred_forall]
  refine MeasurableSet.iInter fun x => MeasurableSet.iInter fun y =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le measurable_const (continuous_abs.measurable.comp
    ((energy_measurable W v x).sub (energy_measurable W v y)))

/-- A single measurable event for the entire recursion, including all
subsequent choices of the transverse perturbation. -/
theorem good_event (hm : 1 ≤ m) (hs : Nested S T m)
    (hw : ∀ r < m, Influence W (T r) (S (r + 1)))
    (hq : ∀ i ∈ S m, Fintype.card (σ i) ≤ q)
    (hz : ∀ i ∈ T (m - 1), ∀ x y, x ≠ y → κ ≤ |v i x - v i y|)
    (hμ : ∀ i ∈ T (m - 1), ConditionalBound μ i Q)
    (hκ : 0 < κ) (hδ : 0 < δ) (hM : 0 ≤ M) (ha : 0 ≤ a) (ha1 : a < 1)
    (hsmall : 2 * M ≤ a * δ) :
    ∃ E : Set (I → ℝ), MeasurableSet E ∧
      μ E ≤ (q : ℝ≥0∞) ^ ((S m).card + (T (m - 1)).card) * Q (2 * δ / κ) ∧
      ∀ h ∉ E, Conditions (energy W v h) S T m M δ a := by
  have hlast : m - 1 < m := by omega
  have hout := hs.outer_subset hlast
  have hlastW := hw _ hlast
  rw [Nat.sub_add_cancel hm] at hlastW
  refine ⟨{h | Gap (energy W v h) (T (m - 1)) δ}ᶜ,
    (gap_measurable W v _ δ).compl, gap_failure_measure hlastW hout hq hz hμ hκ hδ.le, ?_⟩
  intro h he
  have hg : Gap (energy W v h) (T (m - 1)) δ := not_not.mp he
  exact ⟨hs, fun r hr => energy_influence (hw r hr) (hs.outer r hr) v h,
    fun _ hr => hg.restrict (hs.last hr), hδ, hM, ha, ha1, hsmall⟩

variable [∀ i, DecidableEq (σ i)] {V : Op σ}

/-- A Hermitian approximation supported on `U`, with its operator norm
errors and the corresponding bounds for evolution and autocorrelation. -/
def LocalMemory (H Z : Op σ) (U : Finset I) (m : ℕ) (M a : ℝ) : Prop :=
  (∃ P : Op σ, P.IsHermitian ∧ OnSites U P ∧ ‖P - Z‖ ≤ a / (1 - a) ∧
    ‖H * P - P * H‖ ≤ 2 * M * a ^ m) ∧
  ∀ t : ℝ, ‖orbit H Z t - Z‖ ≤ 2 * (a / (1 - a)) + 2 * M * |t| * a ^ m ∧
    (Z * Z = 1 → 1 - corr H Z t ≤ (2 * (a / (1 - a)) + 2 * M * |t| * a ^ m) ^ 2 / 2)

theorem Conditions.local_memory (h : Conditions D S T m M δ a)
    (hv : Admissible V S T m M) (hz : OnSites (S 0) (realDiag z)) (hn : ‖realDiag z‖ ≤ 1) :
    LocalMemory (realDiag D + V) (realDiag z) (S m) m M a := by
  have hp := h.local_copy hv hz hn
  refine ⟨hp, fun t => ?_⟩
  obtain ⟨P, _, _, hd, hc⟩ := hp
  have hh := (realDiag_hermitian D).add hv.hermitian
  have hb := motion_le hh.isSelfAdjoint (realDiag z) P t
  rw [norm_sub_rev (realDiag z) P] at hb
  have he := hb.trans (add_le_add (mul_le_mul_of_nonneg_left hd (by norm_num))
    (mul_le_mul_of_nonneg_left hc (abs_nonneg _)))
  rw [show |t| * (2 * M * a ^ m) = 2 * M * |t| * a ^ m by ring] at he
  refine ⟨he, fun hzz => ?_⟩
  rw [corr_deficit_eq hh (realDiag_hermitian z) hzz]
  exact div_le_div_of_nonneg_right
    ((hsSq_le_sq_opNorm _).trans (pow_le_pow_left₀ (norm_nonneg _) he 2)) (by norm_num)

/-- Local finite-time memory for arbitrary complex perturbations.
The set of exceptional samples is independent of the number of interaction
terms, their supports, their values, and the diagonal contraction to be
protected. All these data can be chosen after the fields. -/
theorem fast_memory (hm : 1 ≤ m) (hs : Nested S T m)
    (hw : ∀ r < m, Influence W (T r) (S (r + 1)))
    (hq : ∀ i ∈ S m, Fintype.card (σ i) ≤ q)
    (hz : ∀ i ∈ T (m - 1), ∀ x y, x ≠ y → κ ≤ |v i x - v i y|)
    (hμ : ∀ i ∈ T (m - 1), ConditionalBound μ i Q)
    (hκ : 0 < κ) (hδ : 0 < δ) (hM : 0 ≤ M) (ha : 0 ≤ a) (ha1 : a < 1)
    (hsmall : 2 * M ≤ a * δ) :
    ∃ E : Set (I → ℝ), MeasurableSet E ∧
      μ E ≤ (q : ℝ≥0∞) ^ ((S m).card + (T (m - 1)).card) * Q (2 * δ / κ) ∧
      ∀ h ∉ E, ∀ (L : Type*) [Fintype L] (R : L → Finset I) (F : L → Op σ)
        (z : Config σ → ℝ), Interaction R F S T m M →
          OnSites (S 0) (realDiag z) → ‖realDiag z‖ ≤ 1 →
          LocalMemory (realDiag (energy W v h) + ∑ l, F l) (realDiag z) (S m) m M a := by
  obtain ⟨E, he, hp, hc⟩ := good_event hm hs hw hq hz hμ hκ hδ hM ha ha1 hsmall
  refine ⟨E, he, hp, ?_⟩
  intro h hh L _ R F z hint hloc hn
  exact (hc h hh).local_memory (hint.admissible fun _ hr => hs.subset hr.le le_rfl) hloc hn

end ProductSystem
end Mbl.Memory
