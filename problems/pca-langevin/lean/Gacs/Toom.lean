import Gacs.ToomDet
import Gacs.Bridge

/-!
# Toom's stability theorem for NEC majority under product-bounded noise

* `nec_exists_violated_set` (deterministic): if a history on `ℤ × ℤ` starts all-`true` and
  `η (t + 1) i = false`, then for some `n ≥ 1` there is a set `F ∈ Cand n (t, i)` of `n`
  distinct updates, all violated. `Cand n (t, i)` is a finite family that depends only on
  `n`, `t`, `i` and has at most `2 · 26 ^ (8 (n - 1))` members (`card_Cand_le`).
* `measure_false_succ_le` (union bound): under `ProductBounded … ε μ`,
  `μ {η | η (t + 1) i = false} ≤ ∑ₙ 2 · 26 ^ (8 n) · ε ^ (n + 1)`.
* `toom_nec_productBounded_explicit`, `toom_nec_productBounded`: the stability theorem with
  `C = 4` and `ε₀ = 1 / (2 · 26 ^ 8)`.
* `toom_nec_flip_productBounded_explicit`: the same for "NEC majority, then negate every cell
  at the steps selected by `s`" (period doubling for `s = fun _ => true`), by the gauge lemma.

No measurability of events is needed: the union bound uses only monotonicity and countable
subadditivity of `μ` (which hold for the outer measure), and the product bound is applied to
the sets `{η | every update of F is violated}` exactly as it is stated.
-/

open MeasureTheory
open scoped ENNReal

namespace Gacs

namespace Toom

/-! ## Excuses exist for NEC majority -/

open Classical in
/-- Concrete excuse maps for a set `W` of wrong points: among the inputs
`p₀ = (t, x, y)`, `p₁ = (t, x, y + 1)`, `p₂ = (t, x + 1, y)` of `(t + 1, x, y)`,
`excuse W 0` is `p₀` if it is wrong and `p₁` otherwise (`L 0 = -x` is maximal on both),
`excuse W 1` is `p₀` if it is wrong and `p₂` otherwise (`L 1 = -y`),
`excuse W 2` is `p₁` if it is wrong and `p₂` otherwise (`L 2 = x + y`). -/
noncomputable def excuse (W : Set Pt) (j : Fin 3) (v : Pt) : Pt :=
  if j = 0 then
    (if (v.1 - 1, v.2.1, v.2.2) ∈ W then (v.1 - 1, v.2.1, v.2.2) else (v.1 - 1, v.2.1, v.2.2 + 1))
  else if j = 1 then
    (if (v.1 - 1, v.2.1, v.2.2) ∈ W then (v.1 - 1, v.2.1, v.2.2) else (v.1 - 1, v.2.1 + 1, v.2.2))
  else
    (if (v.1 - 1, v.2.1, v.2.2 + 1) ∈ W then (v.1 - 1, v.2.1, v.2.2 + 1)
      else (v.1 - 1, v.2.1 + 1, v.2.2))

/-- If wrong points of time `0` are noise and every wrong point of a later time that is not
noise has at least two wrong inputs, then `excuse W` is a system of excuse maps. -/
theorem excuse_spec {W N : Set Pt} (H0 : ∀ x y, (0, x, y) ∈ W → (0, x, y) ∈ N)
    (H1 : ∀ t x y, (t + 1, x, y) ∈ W → (t + 1, x, y) ∉ N →
      ((t, x, y) ∈ W ∧ (t, x, y + 1) ∈ W) ∨ ((t, x, y) ∈ W ∧ (t, x + 1, y) ∈ W) ∨
      ((t, x, y + 1) ∈ W ∧ (t, x + 1, y) ∈ W)) :
    Excuse W N (excuse W) := by
  have key : ∀ v ∈ W, v ∉ N → ∃ t x y, v = (t + 1, x, y) ∧
      (((t, x, y) ∈ W ∧ (t, x, y + 1) ∈ W) ∨ ((t, x, y) ∈ W ∧ (t, x + 1, y) ∈ W) ∨
      ((t, x, y + 1) ∈ W ∧ (t, x + 1, y) ∈ W)) := by
    rintro ⟨t, x, y⟩ hW hN
    cases t with
    | zero => exact absurd (H0 x y hW) hN
    | succ t => exact ⟨t, x, y, rfl, H1 t x y hW hN⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v hW hN j
    obtain ⟨t, x, y, rfl, h⟩ := key v hW hN
    simp only [excuse, Nat.add_sub_cancel]
    split_ifs <;> tauto
  · intro v hW hN j
    obtain ⟨t, x, y, rfl, h⟩ := key v hW hN
    simp only [excuse, Nat.add_sub_cancel, IsInput]
    split_ifs <;> simp
  · intro v hW hN
    obtain ⟨t, x, y, rfl, h⟩ := key v hW hN
    simp only [excuse, Nat.add_sub_cancel, L, ite_true]
    split_ifs <;> rfl
  · intro v hW hN
    obtain ⟨t, x, y, rfl, h⟩ := key v hW hN
    simp only [excuse, Nat.add_sub_cancel, L]
    split_ifs <;> simp_all
  · intro v hW hN
    obtain ⟨t, x, y, rfl, h⟩ := key v hW hN
    simp only [excuse, Nat.add_sub_cancel, L]
    split_ifs <;> simp_all <;> ring

/-- The wrong updates of a history: `(t, i)` with `η (t + 1) i = false`. -/
def wrong (η : History (ℤ × ℤ) Bool) : Set Pt := {p | η (p.1 + 1) p.2 = false}

theorem nec_excuse {η : History (ℤ × ℤ) Bool} (h0 : ∀ i, η 0 i = true) :
    Excuse (wrong η) (violSet necStep η) (excuse (wrong η)) := by
  refine excuse_spec ?_ ?_
  · intro x y hW
    have hW' : η 1 (x, y) = false := hW
    show η (0 + 1) (x, y) ≠ necStep (η 0) (x, y)
    simp [necStep, h0, maj, hW']
  · intro t x y hW hN
    have hW' : η (t + 1 + 1) (x, y) = false := hW
    have hN' : η (t + 1 + 1) (x, y) = necStep (η (t + 1)) (x, y) := by
      by_contra hne
      exact hN hne
    rw [hW'] at hN'
    simp only [necStep, maj] at hN'
    show (η (t + 1) (x, y) = false ∧ η (t + 1) (x, y + 1) = false) ∨
      (η (t + 1) (x, y) = false ∧ η (t + 1) (x + 1, y) = false) ∨
      (η (t + 1) (x, y + 1) = false ∧ η (t + 1) (x + 1, y) = false)
    revert hN'
    cases η (t + 1) (x, y) <;> cases η (t + 1) (x, y + 1) <;> cases η (t + 1) (x + 1, y) <;>
      simp

/-- **Toom's explanation lemma for NEC majority** (deterministic). If a history starts
all-`true` and site `i` is `false` at time `t + 1`, then for some `n ≥ 1` there is a set
`F ∈ Cand n (t, i)` of `n` distinct updates all of which are violated. The family `Cand n (t, i)`
does not depend on the history and has at most `2 · 26 ^ (8 (n - 1))` members. -/
theorem nec_exists_violated_set {η : History (ℤ × ℤ) Bool} (h0 : ∀ i, η 0 i = true) {t : ℕ}
    {i : ℤ × ℤ} (h : η (t + 1) i = false) :
    ∃ n, 1 ≤ n ∧ ∃ F ∈ Cand n (t, i), ∀ p ∈ F, p ∈ violSet necStep η :=
  exists_noise_set (nec_excuse h0) (r := (t, i)) h

end Toom

open Toom

/-! ## The union bound -/

/-- **Peierls sum.** Under the product bound with parameter `ε`, for a law that starts
all-`true` almost surely, the probability that site `i` is `false` at time `t + 1` is at most
`∑ₙ 2 · 26 ^ (8 n) · ε ^ (n + 1)`. -/
theorem measure_false_succ_le (μ : Measure (History (ℤ × ℤ) Bool))
    (h0 : ∀ᵐ η ∂μ, η 0 = fun _ => true) {ε : ℝ≥0∞}
    (hPB : ProductBounded (fun _ => necStep) ε μ) (t : ℕ) (i : ℤ × ℤ) :
    μ {η | η (t + 1) i = false} ≤ ∑' n : ℕ, 2 * 26 ^ (8 * n) * ε ^ (n + 1) := by
  let U : ℕ → Set (History (ℤ × ℤ) Bool) := fun n =>
    ⋃ F ∈ Cand (n + 1) (t, i), {η | ∀ p ∈ F, p ∈ violSetT (fun _ => necStep) η}
  have hsub : μ {η | η (t + 1) i = false} ≤ μ (⋃ n, U n) := by
    refine measure_mono_ae ?_
    filter_upwards [h0] with η hη
    intro hf
    obtain ⟨n, hn, F, hF, hv⟩ := nec_exists_violated_set (fun i => congrFun hη i) hf
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact Set.mem_iUnion.2 ⟨m, Set.mem_iUnion₂.2 ⟨F, hF, hv⟩⟩
  calc μ {η | η (t + 1) i = false} ≤ μ (⋃ n, U n) := hsub
    _ ≤ ∑' n, μ (U n) := measure_iUnion_le U
    _ ≤ ∑' n : ℕ, 2 * 26 ^ (8 * n) * ε ^ (n + 1) := by
        refine tsum_le_tsum fun n => ?_
        calc μ (U n)
            ≤ ∑ F ∈ Cand (n + 1) (t, i), μ {η | ∀ p ∈ F, p ∈ violSetT (fun _ => necStep) η} :=
              measure_biUnion_finset_le _ _
          _ ≤ ∑ _F ∈ Cand (n + 1) (t, i), ε ^ (n + 1) := by
              refine Finset.sum_le_sum fun F hF => ?_
              have := hPB F
              rwa [card_of_mem_Cand hF] at this
          _ = (Cand (n + 1) (t, i)).card * ε ^ (n + 1) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * 26 ^ (8 * n) * ε ^ (n + 1) := by
              gcongr
              have := card_Cand_le (n + 1) (t, i)
              simp only [Nat.add_sub_cancel] at this
              exact_mod_cast this

/-- The geometric series used for both walk counts and rooted tree counts. -/
theorem peierls_sum_le_of_count {B ε : ℝ≥0∞} {k : ℕ} (hε : B ^ k * ε ≤ 2⁻¹) :
    ∑' n : ℕ, 2 * B ^ (k * n) * ε ^ (n + 1) ≤ 4 * ε := by
  have h1 : ∀ n : ℕ, (2 : ℝ≥0∞) * B ^ (k * n) * ε ^ (n + 1) = 2 * ε * (B ^ k * ε) ^ n := by
    intro n
    rw [pow_mul, mul_pow, pow_succ]
    ring
  simp_rw [h1]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have h2 : (2 : ℝ≥0∞)⁻¹ ≤ 1 - B ^ k * ε := by
    refine ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top (by simp) hε) ?_
    calc B ^ k * ε + 2⁻¹ ≤ 2⁻¹ + 2⁻¹ := add_le_add_left hε _
      _ = 1 := ENNReal.inv_two_add_inv_two
  have h3 : (1 - B ^ k * ε)⁻¹ ≤ (2 : ℝ≥0∞) := by
    have := ENNReal.inv_le_inv.2 h2
    rwa [inv_inv] at this
  calc 2 * ε * (1 - B ^ k * ε)⁻¹ ≤ 2 * ε * 2 := by gcongr
    _ = 4 * ε := by ring

/-- The Peierls sum is at most `4 ε` when `26 ^ 8 · ε ≤ 1 / 2`. -/
theorem peierls_sum_le {ε : ℝ≥0∞} (hε : 26 ^ 8 * ε ≤ 2⁻¹) :
    ∑' n : ℕ, 2 * 26 ^ (8 * n) * ε ^ (n + 1) ≤ 4 * ε :=
  peierls_sum_le_of_count hε

/-- **Toom's stability theorem for NEC majority, `ℝ≥0∞` form.** If `26 ^ 8 · ε ≤ 1 / 2`, the
law `μ` starts all-`true` almost surely and satisfies the product bound with parameter `ε`,
then every site is `false` at every time with probability at most `4 ε`. -/
theorem toom_nec_ennreal (μ : Measure (History (ℤ × ℤ) Bool))
    (h0 : ∀ᵐ η ∂μ, η 0 = fun _ => true) {ε : ℝ≥0∞} (hε : 26 ^ 8 * ε ≤ 2⁻¹)
    (hPB : ProductBounded (fun _ => necStep) ε μ) (t : ℕ) (i : ℤ × ℤ) :
    μ {η | η t i = false} ≤ 4 * ε := by
  cases t with
  | zero =>
    have : μ {η | η 0 i = false} ≤ μ (∅ : Set (History (ℤ × ℤ) Bool)) := by
      refine measure_mono_ae ?_
      filter_upwards [h0] with η hη
      intro hf
      have hf' : η 0 i = false := hf
      rw [hη] at hf'
      exact absurd hf' (by simp)
    rw [measure_empty] at this
    exact this.trans zero_le
  | succ t => exact (measure_false_succ_le μ h0 hPB t i).trans (peierls_sum_le hε)

/-- **Toom's stability theorem for NEC majority under product-bounded noise, explicit
constants.** Let `0 ≤ ε < 1 / (2 · 26 ^ 8)`. Let `μ` be any probability law on histories
`ℕ → ℤ × ℤ → Bool` that starts all-`true` almost surely and such that for every finite set `A`
of updates the probability that all updates of `A` violate NEC majority is at most `ε ^ |A|`
(nothing is assumed about what a violated update writes, nor about independence). Then for
every time `t` and site `i`, `μ {η | η t i = false} ≤ 4 ε`.

(The hypothesis that `μ` is a probability measure is not used in the proof.) -/
theorem toom_nec_productBounded_explicit :
    ∀ ε : ℝ, 0 ≤ ε → ε < 1 / (2 * 26 ^ 8) →
      ∀ μ : Measure (History (ℤ × ℤ) Bool), IsProbabilityMeasure μ →
        (∀ᵐ η ∂μ, η 0 = fun _ => true) →
        ProductBounded (fun _ => necStep) (ENNReal.ofReal ε) μ →
          ∀ (t : ℕ) (i : ℤ × ℤ), μ {η | η t i = false} ≤ ENNReal.ofReal (4 * ε) := by
  intro ε hε0 hε μ _ h0 hPB t i
  have hε' : (26 : ℝ≥0∞) ^ 8 * ENNReal.ofReal ε ≤ 2⁻¹ := by
    have e1 : (26 : ℝ≥0∞) ^ 8 * ENNReal.ofReal ε = ENNReal.ofReal (26 ^ 8 * ε) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
      norm_num
    have e2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    rw [e1, e2]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [lt_div_iff₀ (by positivity)] at hε
    linarith
  have := toom_nec_ennreal μ h0 hε' hPB t i
  rwa [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

/-- **Toom's stability theorem for NEC majority under product-bounded noise.** There are
constants `C` and `ε₀ > 0` (`C = 4`, `ε₀ = 1 / (2 · 26 ^ 8)`, see
`toom_nec_productBounded_explicit`) such that for `0 ≤ ε < ε₀` and every probability law `μ` on
histories of `ℤ × ℤ` that starts all-`true` almost surely and satisfies the product bound
`ProductBounded (fun _ => necStep) ε μ` (for every finite set of updates, the probability that
all of them are violated is at most `ε ^ |A|`), every site at every time is `false` with
probability at most `C ε`. -/
theorem toom_nec_productBounded :
    ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 ≤ ε → ε < ε₀ →
      ∀ μ : Measure (History (ℤ × ℤ) Bool), IsProbabilityMeasure μ →
        (∀ᵐ η ∂μ, η 0 = fun _ => true) →
        ProductBounded (fun _ => necStep) (ENNReal.ofReal ε) μ →
          ∀ (t : ℕ) (i : ℤ × ℤ), μ {η | η t i = false} ≤ ENNReal.ofReal (C * ε) :=
  ⟨4, 1 / (2 * 26 ^ 8), by positivity, toom_nec_productBounded_explicit⟩

/-- **Non-vacuity.** The fault-free all-`true` history, as a Dirac measure, satisfies the
hypotheses of `toom_nec_productBounded` for every `ε`. -/
theorem toom_hypotheses_dirac (ε : ℝ≥0∞) :
    IsProbabilityMeasure (Measure.dirac (fun _ _ => true : History (ℤ × ℤ) Bool)) ∧
      (∀ᵐ η ∂Measure.dirac (fun _ _ => true : History (ℤ × ℤ) Bool), η 0 = fun _ => true) ∧
      ProductBounded (fun _ => necStep) ε
        (Measure.dirac (fun _ _ => true : History (ℤ × ℤ) Bool)) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [ae_dirac_eq]
    exact Filter.eventually_pure.2 rfl
  · intro A
    rcases A.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · simp
    · have hnot : (fun _ _ => true : History (ℤ × ℤ) Bool) ∉
          {η : History (ℤ × ℤ) Bool | ∀ p ∈ A, p ∈ violSetT (fun _ => necStep) η} := by
        intro h
        exact h p hp (by simp [necStep, maj])
      rw [Measure.dirac_apply, Set.indicator_of_notMem hnot]
      exact zero_le

/-! ## NEC majority followed by global flips (period doubling) -/

/-- **Stability of "NEC majority, then negate every cell at the steps selected by `s`".**
Let `0 ≤ ε < 1 / (2 · 26 ^ 8)` and let `μ` be a probability law on histories that starts
all-`true` almost surely and satisfies the product bound for the time-dependent rule
`flipStep s necStep`. The fault-free history from all-`true` is `!gaugeBit s t` everywhere at
time `t` (`gaugeBit s t` is the parity of the number of flips before time `t`), and every site
at every time carries the opposite value `gaugeBit s t` with probability at most `4 ε`. For
`s = fun _ => true` the fault-free history has period two. -/
theorem toom_nec_flip_productBounded_explicit (s : ℕ → Bool) :
    ∀ ε : ℝ, 0 ≤ ε → ε < 1 / (2 * 26 ^ 8) →
      ∀ μ : Measure (History (ℤ × ℤ) Bool), IsProbabilityMeasure μ →
        (∀ᵐ η ∂μ, η 0 = fun _ => true) →
        ProductBounded (flipStep s necStep) (ENNReal.ofReal ε) μ →
          ∀ (t : ℕ) (i : ℤ × ℤ), μ {η | η t i = gaugeBit s t} ≤ ENNReal.ofReal (4 * ε) := by
  intro ε hε0 hε μ hμ h0 hPB t i
  have hmeas : Measurable (gauge s : History (ℤ × ℤ) Bool → History (ℤ × ℤ) Bool) :=
    measurable_gauge s
  have hprob : IsProbabilityMeasure (μ.map (gauge s)) :=
    inferInstance
  have h0' : ∀ᵐ η ∂(μ.map (gauge s)), η 0 = fun _ => true := by
    rw [ae_iff]
    have e0 : μ.map (gauge s) {η | ¬η 0 = fun _ => true} =
        μ (gauge s ⁻¹' {η | ¬η 0 = fun _ => true}) := (gaugeEquiv s).map_apply _
    rw [e0]
    refine measure_mono_null ?_ (ae_iff.1 h0)
    intro η hη hη0
    apply hη
    show gauge s η 0 = fun _ => true
    funext x
    simp [gauge, gaugeBit, hη0]
  have hPB' : ProductBounded (fun _ => necStep) (ENNReal.ofReal ε) (μ.map (gauge s)) :=
    (productBounded_map_gauge_iff necStep_negEquivariant s _ μ).2 hPB
  have key := toom_nec_productBounded_explicit ε hε0 hε (μ.map (gauge s)) hprob h0' hPB' t i
  have e : μ.map (gauge s) {η | η t i = false} = μ (gauge s ⁻¹' {η | η t i = false}) :=
    (gaugeEquiv s).map_apply _
  rw [e] at key
  refine (measure_mono ?_).trans key
  intro η hη
  have hη' : η t i = gaugeBit s t := hη
  show xor (η t i) (gaugeBit s t) = false
  rw [hη']
  simp

theorem gaugeBit_const_true (t : ℕ) : gaugeBit (fun _ => true) t = decide (t % 2 = 1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [gaugeBit, ih]
    rcases Nat.mod_two_eq_zero_or_one t with h | h <;>
      simp [h, Nat.add_mod]

/-- **Period-doubled NEC majority.** For the rule "NEC majority, then negate every cell" at
every step, started from all-`true`, the fault-free history is all-`true` at even times and
all-`false` at odd times. Under the product bound with `0 ≤ ε < 1 / (2 · 26 ^ 8)` for this rule,
every site at every time `t` carries the wrong value (`true` iff `t` is odd) with probability at
most `4 ε`. -/
theorem toom_nec_periodTwo_explicit :
    ∀ ε : ℝ, 0 ≤ ε → ε < 1 / (2 * 26 ^ 8) →
      ∀ μ : Measure (History (ℤ × ℤ) Bool), IsProbabilityMeasure μ →
        (∀ᵐ η ∂μ, η 0 = fun _ => true) →
        ProductBounded (flipStep (fun _ => true) necStep) (ENNReal.ofReal ε) μ →
          ∀ (t : ℕ) (i : ℤ × ℤ),
            μ {η | η t i = decide (t % 2 = 1)} ≤ ENNReal.ofReal (4 * ε) := by
  intro ε hε0 hε μ hμ h0 hPB t i
  have := toom_nec_flip_productBounded_explicit (fun _ => true) ε hε0 hε μ hμ h0 hPB t i
  rwa [gaugeBit_const_true] at this

end Gacs
