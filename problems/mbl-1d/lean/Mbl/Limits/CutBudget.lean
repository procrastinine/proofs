module

public import Mbl.Limits.CutMoment

/-!
# A common random budget for a countable search

The failure events need not be nested in the budget. Once there is
an exponential estimate at each integer budget, selecting the first
successful one gives a measurable integer with an exponential tail.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open MeasureTheory Filter
open scoped Topology ENNReal

namespace CutScale

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

/-- The constant in the tail bound is independent of the events. -/
theorem budget_with_tail {B : ℕ → Set Ω} {L : ℝ}
    (hB : ∀ n, MeasurableSet (B n)) (hL : 0 < L)
    (htail : ∀ n : ℕ, 1 ≤ n → P.real (B n) ≤ Real.exp (1-(n : ℝ)) * L) :
    ∃ Y : Ω → ℕ, Measurable Y ∧
      (∀ u : ℝ, 1 ≤ u → P.real {ω | u < (Y ω : ℝ)} ≤ Real.exp 2 * L * Real.exp (-u)) ∧
      ∀ᵐ ω ∂P, 1 ≤ Y ω ∧ ω ∉ B (Y ω) := by
  classical
  let A (n : ℕ) := {ω | 1 ≤ n ∧ ω ∉ B n}
  let U := ⋃ n, A n
  have hA (n : ℕ) : MeasurableSet (A n) :=
    (MeasurableSet.const (1 ≤ n)).inter (hB n).compl
  have hU : MeasurableSet U := MeasurableSet.iUnion hA
  let p (ω : Ω) (n : ℕ) := ω ∈ A n ∨ ω ∉ U
  have hp (ω : Ω) : ∃ n, p ω n := by
    by_cases hω : ω ∈ U
    · obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hω
      exact ⟨n,Or.inl hn⟩
    · exact ⟨0,Or.inr hω⟩
  let Y (ω : Ω) := Nat.find (hp ω)
  have hY : Measurable Y := measurable_find hp (fun n => (hA n).union hU.compl)
  refine ⟨Y,hY,?_,?_⟩
  · intro u hu
    have hn : 1 ≤ ⌊u⌋₊ := Nat.le_floor (by simpa using hu)
    have hsub : {ω | u < Y ω} ⊆ B ⌊u⌋₊ := by
      intro ω hω
      by_contra hb
      have hd := Nat.find_min' (hp ω) (m := ⌊u⌋₊) (Or.inl ⟨hn,hb⟩)
      exact (show u < Y ω from hω).not_ge
        ((Nat.cast_le.mpr hd).trans (Nat.floor_le (zero_le_one.trans hu)))
    refine ((measureReal_mono hsub).trans
      (htail _ hn)).trans ?_
    have he : Real.exp (1 - (⌊u⌋₊ : ℝ)) ≤ Real.exp 2 * Real.exp (-u) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith [Nat.lt_floor_add_one u]
    exact (mul_le_mul_of_nonneg_right he hL.le).trans_eq (mul_right_comm _ _ _)
  · have hae : ∀ᵐ ω ∂P, ω ∈ U := by
      have ht : Tendsto (fun n : ℕ => Real.exp (1-(n : ℝ)) * L) atTop (𝓝 0) := by
        have hb : Tendsto (fun n : ℕ => 1 - (n : ℝ)) atTop atBot := by
          refine tendsto_atBot.mpr fun b => ?_
          filter_upwards [tendsto_natCast_atTop_atTop.eventually
            (eventually_ge_atTop (1-b))] with n hn
          linarith
        have he := Real.tendsto_exp_atBot.comp hb
        simpa only [Function.comp_def, zero_mul] using he.mul_const L
      rw [ae_iff, ← measureReal_eq_zero_iff]
      refine le_antisymm (ge_of_tendsto ht ?_) measureReal_nonneg
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      refine le_trans (measureReal_mono ?_)
        (htail _ hn)
      intro ω hω
      by_contra hb
      exact hω (Set.mem_iUnion.mpr ⟨n,hn,hb⟩)
    filter_upwards [hae] with ω hω
    have hn := (Nat.find_spec (hp ω)).resolve_right (not_not.mpr hω)
    exact hn

theorem budget {B : ℕ → Set Ω} {L : ℝ}
    (hB : ∀ n, MeasurableSet (B n)) (hL : 0 < L)
    (htail : ∀ n : ℕ, 1 ≤ n → P.real (B n) ≤ Real.exp (1-(n : ℝ)) * L) :
    ∃ Y : Ω → ℕ, Measurable Y ∧
      (∃ K : ℝ, 0 < K ∧ ∀ u : ℝ, 1 ≤ u → P.real {ω | u < (Y ω : ℝ)} ≤ K * Real.exp (-u)) ∧
      ∀ᵐ ω ∂P, 1 ≤ Y ω ∧ ω ∉ B (Y ω) := by
  obtain ⟨Y,hY,ht,ha⟩ := budget_with_tail hB hL htail
  exact ⟨Y,hY,⟨Real.exp 2 * L,by positivity,ht⟩,ha⟩

end CutScale

end Mbl.Limits
