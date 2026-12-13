import Gacs.Toom

/-!
# Defects dominated by NEC majority with a product-bounded thermal set

`Toom.lean` bounds the probability of a `false` site for a random history whose *own*
violation set satisfies the product bound. In applications the random field is usually not a
noisy NEC majority history. One has instead, on some probability space `(Ω, P)`,

* a random set `Θ ω` of updates (the "thermal set"), for which the product bound holds:
  `P {ω | A ⊆ Θ ω} ≤ ε ^ |A|` for every finite set `A` of updates, and
* a random field `ζ ω : ℕ → ℤ × ℤ → Bool` of "good" (`true`) and "defect" (`false`) marks which
  starts all-good and in which **a site with two good inputs is written good off `Θ`**: if
  the update `(t, i)` is not in `Θ ω` and at least two of the three sites `i`, `i + (0,1)`,
  `i + (1,0)` are good at time `t`, then `i` is good at time `t + 1`.

Nothing else is assumed: a site with fewer than two good inputs, or an update in `Θ ω`, may be
written good or defect; `ζ` need not be a trajectory of anything, need not be measurable, and
the events `{ω | p ∈ Θ ω}` need not be measurable either.

`toom_nec_defects_dominated` says that then, for `ε < 1 / (2 · 26 ^ 8)`, every site at every
time is a defect with probability at most `4 ε`: the same conclusion and constants as
`toom_nec_productBounded_explicit`.

## Indexing convention

It is the convention of `violSetT` (`CA.lean`): an update `p = (t, i)` carries the **input**
time. It stands for the computation of the state of site `i` at time `t + 1` from the
configuration at time `t`. So `(t, i) ∈ Θ ω` means that the value `ζ ω (t + 1) i` is
unconstrained, and `(t, i) ∉ Θ ω` constrains `ζ ω (t + 1) i` in terms of `ζ ω t`. Time `0` is
the initial condition and is not the output of any update.

## Proof

For a fixed `ω`, `ζ ω` dominates pointwise the history `lowHistory necStep (Θ ω)` that starts
all-`true`, follows NEC majority off `Θ ω` and writes `false` on `Θ ω`
(`lowHistory_le_of_good`, by induction on time and monotonicity of majority). The violation set
of that history is contained in `Θ ω`. So if `ζ ω (t + 1) i = false`, Toom's explanation lemma
`Toom.nec_exists_violated_set`, applied to the dominating history, gives `n ≥ 1` and a set
`F ∈ Toom.Cand n (t, i)` of `n` updates, all in `Θ ω` (`nec_exists_thermal_set`). The union
bound over `F`, the count `Toom.card_Cand_le` and the Peierls sum `peierls_sum_le` finish the
proof exactly as in `measure_false_succ_le`.

The union bound is carried out on `Ω` rather than obtained by pushing `P` forward to the space
of histories and quoting `toom_nec_productBounded_explicit`. Pushing forward needs `ω ↦ Θ ω` to
be measurable, and the union bound needs no measurability at all (only monotonicity and
countable subadditivity of `P`). The theorems of `Toom.lean` are the special case `Ω =` the
space of histories, `Θ =` the violation set, `ζ =` the history itself
(`toom_nec_ennreal_of_defects_dominated`).

## Flips

There is no separate version for dynamics with global flips (period doubling). If the marks
are defined relative to the ordered period-two state, that is if `ζ` is the gauge-transformed
field (`gauge`, `Gauge.lean`), the flips are already removed and the hypothesis on `ζ` is
literally the one above.
-/

open MeasureTheory
open scoped ENNReal

namespace Gacs

/-- **Pointwise domination, one-sided form.** Let `F` be a monotone step and `Θ` a set of
updates. If `ζ` starts all-`true` and, at every update `(t, x)` outside `Θ`, `ζ (t + 1) x` is
`true` whenever `F (ζ t) x` is `true`, then `lowHistory F Θ ≤ ζ` at every space-time point.
Unlike `lowHistory_le`, `ζ` may violate `F` off `Θ` in the upward direction. -/
theorem lowHistory_le_of_good {X : Type*} {F : Step X Bool} (hF : Monotone F)
    {Θ : Set (ℕ × X)} {ζ : History X Bool} (h0 : ∀ x, ζ 0 x = true)
    (hstep : ∀ t x, (t, x) ∉ Θ → F (ζ t) x = true → ζ (t + 1) x = true) (t : ℕ) (x : X) :
    lowHistory F Θ t x ≤ ζ t x := by
  induction t generalizing x with
  | zero => simp [lowHistory_zero, h0 x]
  | succ t ih =>
    by_cases hp : (t, x) ∈ Θ
    · rw [lowHistory_succ_of_mem hp]
      exact Bool.false_le _
    · rw [lowHistory_succ_of_not_mem hp]
      have hmono : F (lowHistory F Θ t) x ≤ F (ζ t) x := hF (fun y => ih y) x
      cases hn : F (ζ t) x
      · rw [hn] at hmono
        exact hmono.trans (Bool.false_le _)
      · rw [hstep t x hp hn]
        exact Bool.le_true _

/-- **Explanation lemma for a dominated field** (deterministic). Let `Θ` be a set of updates
and let `ζ` start all-`true` and be `true` at time `t + 1` at every site `i` with
`(t, i) ∉ Θ` whose NEC majority at time `t` is `true`. If `ζ (t + 1) i = false`, then for some
`n ≥ 1` there is a set `F ∈ Toom.Cand n (t, i)` of `n` distinct updates, all in `Θ`. -/
theorem nec_exists_thermal_set {Θ : Set (ℕ × (ℤ × ℤ))} {ζ : History (ℤ × ℤ) Bool}
    (h0 : ∀ i, ζ 0 i = true)
    (hstep : ∀ t i, (t, i) ∉ Θ → necStep (ζ t) i = true → ζ (t + 1) i = true) {t : ℕ}
    {i : ℤ × ℤ} (h : ζ (t + 1) i = false) :
    ∃ n, 1 ≤ n ∧ ∃ F ∈ Toom.Cand n (t, i), ∀ p ∈ F, p ∈ Θ := by
  have hlow : lowHistory necStep Θ (t + 1) i = false := by
    have hle := lowHistory_le_of_good necStep_monotone h0 hstep (t + 1) i
    rw [h] at hle
    cases hl : lowHistory necStep Θ (t + 1) i
    · rfl
    · rw [hl] at hle
      exact absurd hle (by decide)
  obtain ⟨n, hn, F, hF, hv⟩ :=
    Toom.nec_exists_violated_set (lowHistory_zero necStep Θ) hlow
  exact ⟨n, hn, F, hF, fun p hp => violSet_lowHistory_subset necStep Θ (hv p hp)⟩

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Peierls sum for a dominated field.** The analogue of `measure_false_succ_le` on an
arbitrary measure space, with the thermal set `Θ` in place of the violation set. -/
theorem measure_defect_succ_le (P : Measure Ω) (Θ : Ω → Set (ℕ × (ℤ × ℤ)))
    (ζ : Ω → History (ℤ × ℤ) Bool) {ε : ℝ≥0∞}
    (hΘ : ∀ A : Finset (ℕ × (ℤ × ℤ)), P {ω | ∀ p ∈ A, p ∈ Θ ω} ≤ ε ^ A.card)
    (h0 : ∀ᵐ ω ∂P, ζ ω 0 = fun _ => true)
    (hstep : ∀ᵐ ω ∂P, ∀ (t : ℕ) (i : ℤ × ℤ),
      (t, i) ∉ Θ ω → necStep (ζ ω t) i = true → ζ ω (t + 1) i = true)
    (t : ℕ) (i : ℤ × ℤ) :
    P {ω | ζ ω (t + 1) i = false} ≤ ∑' n : ℕ, 2 * 26 ^ (8 * n) * ε ^ (n + 1) := by
  let U : ℕ → Set Ω := fun n =>
    ⋃ F ∈ Toom.Cand (n + 1) (t, i), {ω | ∀ p ∈ F, p ∈ Θ ω}
  have hsub : P {ω | ζ ω (t + 1) i = false} ≤ P (⋃ n, U n) := by
    refine measure_mono_ae ?_
    filter_upwards [h0, hstep] with ω hω hs
    intro hf
    obtain ⟨n, hn, F, hF, hv⟩ := nec_exists_thermal_set (fun i => congrFun hω i) hs hf
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact Set.mem_iUnion.2 ⟨m, Set.mem_iUnion₂.2 ⟨F, hF, hv⟩⟩
  calc P {ω | ζ ω (t + 1) i = false} ≤ P (⋃ n, U n) := hsub
    _ ≤ ∑' n, P (U n) := measure_iUnion_le U
    _ ≤ ∑' n : ℕ, 2 * 26 ^ (8 * n) * ε ^ (n + 1) := by
        refine tsum_le_tsum fun n => ?_
        calc P (U n)
            ≤ ∑ F ∈ Toom.Cand (n + 1) (t, i), P {ω | ∀ p ∈ F, p ∈ Θ ω} :=
              measure_biUnion_finset_le _ _
          _ ≤ ∑ _F ∈ Toom.Cand (n + 1) (t, i), ε ^ (n + 1) := by
              refine Finset.sum_le_sum fun F hF => ?_
              have := hΘ F
              rwa [Toom.card_of_mem_Cand hF] at this
          _ = (Toom.Cand (n + 1) (t, i)).card * ε ^ (n + 1) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * 26 ^ (8 * n) * ε ^ (n + 1) := by
              gcongr
              have := Toom.card_Cand_le (n + 1) (t, i)
              simp only [Nat.add_sub_cancel] at this
              exact_mod_cast this

/-- **Defect domination, `ℝ≥0∞` form.** If `26 ^ 8 · ε ≤ 1 / 2`, the thermal set `Θ` satisfies
the product bound with parameter `ε` under `P`, and almost surely `ζ` starts all-`true` and
writes `true` at every update outside `Θ` whose NEC majority is `true`, then every site is
`false` at every time with probability at most `4 ε`. -/
theorem toom_nec_defects_dominated_ennreal (P : Measure Ω) (Θ : Ω → Set (ℕ × (ℤ × ℤ)))
    (ζ : Ω → History (ℤ × ℤ) Bool) {ε : ℝ≥0∞} (hε : 26 ^ 8 * ε ≤ 2⁻¹)
    (hΘ : ∀ A : Finset (ℕ × (ℤ × ℤ)), P {ω | ∀ p ∈ A, p ∈ Θ ω} ≤ ε ^ A.card)
    (h0 : ∀ᵐ ω ∂P, ζ ω 0 = fun _ => true)
    (hstep : ∀ᵐ ω ∂P, ∀ (t : ℕ) (i : ℤ × ℤ),
      (t, i) ∉ Θ ω → necStep (ζ ω t) i = true → ζ ω (t + 1) i = true)
    (t : ℕ) (i : ℤ × ℤ) :
    P {ω | ζ ω t i = false} ≤ 4 * ε := by
  cases t with
  | zero =>
    have : P {ω | ζ ω 0 i = false} ≤ P (∅ : Set Ω) := by
      refine measure_mono_ae ?_
      filter_upwards [h0] with ω hω
      intro hf
      have hf' : ζ ω 0 i = false := hf
      rw [hω] at hf'
      exact absurd hf' (by simp)
    rw [measure_empty] at this
    exact this.trans zero_le
  | succ t => exact (measure_defect_succ_le P Θ ζ hΘ h0 hstep t i).trans (peierls_sum_le hε)

/-- **Defects are dominated by NEC majority with a product-bounded thermal set.**
Let `P` be a measure on `Ω`, `Θ ω` a random set of updates and `ζ ω` a random field of marks
(`true` = good, `false` = defect) on `ℕ × ℤ²`. Let `0 ≤ ε < 1 / (2 · 26 ^ 8)` and assume:

1. *product bound for `Θ`:* for every finite set `A` of updates, the probability that all of
   `A` lies in `Θ` is at most `ε ^ |A|`;
2. *ordered start:* almost surely `ζ ω 0` is all-`true`;
3. *a site with two good inputs is written good off `Θ`:* almost surely, for all `t` and `i`,
   if `(t, i) ∉ Θ ω` and `necStep (ζ ω t) i = true` (at least two of `ζ ω t i`,
   `ζ ω t (i.1, i.2 + 1)`, `ζ ω t (i.1 + 1, i.2)` are `true`), then `ζ ω (t + 1) i = true`.

Then for every time `t` and site `i`, `P {ω | ζ ω t i = false} ≤ 4 ε`.

An update `(t, i)` carries the input time, as in `violSetT`: it is the computation of the mark
of `i` at time `t + 1` from the marks at time `t`.

No measurability is assumed, neither of `ζ` nor of the events `{ω | p ∈ Θ ω}`; for a set that
is not measurable `P` is the outer measure. `P` need not be a probability measure (hypothesis 1
with `A = ∅` gives `P univ ≤ 1`), and the hypothesis `0 ≤ ε` is not used in the proof. -/
theorem toom_nec_defects_dominated (P : Measure Ω) (Θ : Ω → Set (ℕ × (ℤ × ℤ)))
    (ζ : Ω → History (ℤ × ℤ) Bool) :
    ∀ ε : ℝ, 0 ≤ ε → ε < 1 / (2 * 26 ^ 8) →
      (∀ A : Finset (ℕ × (ℤ × ℤ)),
        P {ω | ∀ p ∈ A, p ∈ Θ ω} ≤ ENNReal.ofReal ε ^ A.card) →
      (∀ᵐ ω ∂P, ζ ω 0 = fun _ => true) →
      (∀ᵐ ω ∂P, ∀ (t : ℕ) (i : ℤ × ℤ),
        (t, i) ∉ Θ ω → necStep (ζ ω t) i = true → ζ ω (t + 1) i = true) →
      ∀ (t : ℕ) (i : ℤ × ℤ), P {ω | ζ ω t i = false} ≤ ENNReal.ofReal (4 * ε) := by
  intro ε _ hε hΘ h0 hstep t i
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
  have := toom_nec_defects_dominated_ennreal P Θ ζ hε' hΘ h0 hstep t i
  rwa [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

/-- **Consistency with `Toom.lean`.** `toom_nec_ennreal` is the case of
`toom_nec_defects_dominated_ennreal` in which `Ω` is the space of histories, the thermal set is
the violation set of the history and the field of marks is the history itself. In particular
the two files use the same indexing of updates. -/
theorem toom_nec_ennreal_of_defects_dominated (μ : Measure (History (ℤ × ℤ) Bool))
    (h0 : ∀ᵐ η ∂μ, η 0 = fun _ => true) {ε : ℝ≥0∞} (hε : 26 ^ 8 * ε ≤ 2⁻¹)
    (hPB : ProductBounded (fun _ => necStep) ε μ) (t : ℕ) (i : ℤ × ℤ) :
    μ {η | η t i = false} ≤ 4 * ε := by
  refine toom_nec_defects_dominated_ennreal μ (fun η => violSetT (fun _ => necStep) η)
    (fun η => η) hε hPB h0 (Filter.Eventually.of_forall fun η t i hp hn => ?_) t i
  have h : η (t + 1) i = necStep (η t) i := by
    by_contra hne
    exact hp hne
  exact h.trans hn

end Gacs
