module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# From a single cut to several cuts

The transfers at the chosen cuts are random variables in one measurement.
We use identical marginal probabilities and a bound on the mean square
difference between transfers. The transfers themselves may be correlated.
-/

@[expose] public section
noncomputable section

open MeasureTheory Finset

namespace Mbl.Retention

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {k n : ℕ} {R K B : ℝ} {X : Fin (k+1) → Ω → ℝ} {p : ℝ → ℝ}

/-- All k+1 cut transfers lie within K of zero. -/
def allSmall (X : Fin (k+1) → Ω → ℝ) (K : ℝ) : Set Ω :=
  {ω | ∀ i, |X i ω| ≤ K}

theorem measurableSet_allSmall (hX : ∀ i, Measurable (X i)) (K : ℝ) :
    MeasurableSet (allSmall X K) := by
  rw [allSmall, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    measurableSet_le (continuous_abs.measurable.comp (hX i)) measurable_const

omit [IsProbabilityMeasure μ] in
private lemma large_change {Z : Ω → ℝ} (hn : 0 < n) (hB : 0 < B)
    (hint : Integrable (fun ω => Z ω ^ 2) μ)
    (h : ∫ ω, Z ω ^ 2 ∂μ ≤ 4 * k * n) :
    μ.real {ω | (2*B*√(n : ℝ)) ^ 2 ≤ Z ω ^ 2} ≤ k / B^2 := by
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => sq_nonneg (Z ω)) hint ((2*B*√(n : ℝ))^2)
  refine (mul_le_mul_iff_right₀ (show 0 < (2*B*√(n : ℝ))^2 by positivity)).mp ?_
  refine (hmark.trans h).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- A small transfer at the first cut forces small transfers throughout,
except where a cut is in the annulus (K,R+2B√n] or has changed by
more than 2B√n from the first one. -/
theorem first_cut (hn : 0 < n) (hB : 0 < B) (hRK : R ≤ K)
    (hK : K ≤ R + 2*B*√(n : ℝ))
    (hX : ∀ i, Measurable (X i))
    (hstationary : ∀ i r, μ.real {ω | |X i ω| ≤ r} = p r)
    (hint : ∀ j : Fin k, Integrable (fun ω => (X j.succ ω - X 0 ω)^2) μ)
    (hchange : ∀ j : Fin k, ∫ ω, (X j.succ ω - X 0 ω)^2 ∂μ ≤ 4*k*n) :
    p R ≤ μ.real (allSmall X K) +
      k * (p (R + 2*B*√(n : ℝ)) - p K + k / B^2) := by
  let S := R + 2*B*√(n : ℝ)
  let ann (j : Fin k) := {ω | |X j.succ ω| ≤ S} \ {ω | |X j.succ ω| ≤ K}
  let jump (j : Fin k) := {ω | (2*B*√(n : ℝ))^2 ≤ (X j.succ ω - X 0 ω)^2}
  have ha (j : Fin k) : μ.real (ann j) = p S - p K := by
    have hsub : {ω | |X j.succ ω| ≤ K} ⊆ {ω | |X j.succ ω| ≤ S} :=
      fun _ h => le_trans h hK
    unfold ann
    rw [measureReal_sdiff hsub
      (measurableSet_le (continuous_abs.measurable.comp (hX j.succ)) measurable_const),
      hstationary, hstationary]
  have hj (j : Fin k) : μ.real (jump j) ≤ k / B^2 :=
    large_change (Z := fun ω => X j.succ ω - X 0 ω) hn hB (hint j) (hchange j)
  have hsub : {ω | |X 0 ω| ≤ R} ⊆
      allSmall X K ∪ ⋃ j, ann j ∪ jump j := by
    intro ω hω
    change |X 0 ω| ≤ R at hω
    by_cases h : ω ∈ allSmall X K
    · exact Or.inl h
    change ¬∀ i, |X i ω| ≤ K at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    refine Or.inr ?_
    cases i using Fin.cases with
    | zero => exact False.elim (not_lt.mpr (hω.trans hRK) hi)
    | succ j =>
      refine Set.mem_iUnion.mpr ⟨j,?_⟩
      by_cases hs : |X j.succ ω| ≤ S
      · exact Or.inl ⟨hs,not_le.mpr hi⟩
      have hle : 2*B*√(n : ℝ) ≤ |X j.succ ω - X 0 ω| := by
        unfold S at hs
        linarith [abs_sub_abs_le_abs_sub (X j.succ ω) (X 0 ω)]
      right
      change (2*B*√(n : ℝ))^2 ≤ (X j.succ ω - X 0 ω)^2
      rw [← sq_abs (X j.succ ω - X 0 ω)]
      exact pow_le_pow_left₀ (by positivity) hle 2
  rw [← hstationary 0 R]
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ?_))
  refine (measureReal_iUnion_fintype_le (fun j => ann j ∪ jump j)).trans ?_
  calc
    _ ≤ ∑ _ : Fin k, (p S - p K + k / B^2) := sum_le_sum fun j _ =>
      (measureReal_union_le _ _).trans (add_le_add (ha j).le (hj j))
    _ = _ := by simp [S, mul_add]

end Mbl.Retention
