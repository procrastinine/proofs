import Gacs.PredictableTests

/-!
# Uniform control at arbitrary stopping times

A threshold can be reached on different branches at different times.
The same bound works even with no deterministic bound on this time.
-/

open MeasureTheory
open scoped ENNReal
noncomputable section

namespace Gacs.Predictable.Plan

variable {Ω A : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Countable A] (P : Plan μ A)

def hits (t n : ℕ) (d : ℝ≥0∞) := {w | ∃ k ≤ n, 1 ≤ d * P.score t k w}

theorem finite_hits (t n : ℕ) {H : Set Ω} (hh : MeasurableSet[P.prior t] H) (d : ℝ≥0∞) :
    μ (P.hits t n d ∩ H) ≤ d * μ H := by
  induction n generalizing t H d with
  | zero =>
    by_cases hd : 1 ≤ d
    · exact (measure_mono Set.inter_subset_right).trans (le_mul_of_one_le_left' hd)
    · simp [hits, score, hd]
  | succ n ih =>
    by_cases hd : 1 ≤ d
    · exact (measure_mono Set.inter_subset_right).trans (le_mul_of_one_le_left' hd)
    have hP (a : A) : MeasurableSet[P.prior t] (P.part t H a) :=
      hh.inter (P.known t a)
    have hm (a : A) := P.incl t _ (hP a)
    have hd' := P.part_disjoint t H
    rw [← P.part_eq t H, Set.inter_iUnion, measure_iUnion hd' hm, ← ENNReal.tsum_mul_left]
    refine (measure_iUnion_le _).trans (tsum_le_tsum fun a => ?_)
    have hsubset : P.hits t (n+1) d ∩ P.part t H a ⊆
        P.hits (t+1) n (d * P.stake t a) ∩ (P.event t a ∩ P.part t H a) := by
      rintro w ⟨⟨k,hk,hw⟩,ha⟩
      cases k with
      | zero => exact (hd (by simpa [score] using hw)).elim
      | succ k =>
        rw [P.part_score t k H a ha] at hw
        by_cases he : w ∈ P.event t a
        · rw [Set.indicator_of_mem he] at hw
          exact ⟨⟨k,Nat.le_of_succ_le_succ hk,by simpa [mul_assoc] using hw⟩,he,ha⟩
        · simp [he] at hw
    have he := ih (t+1) ((P.observed t a).inter (P.grow t _ (hP a))) (d * P.stake t a)
    refine ((measure_mono hsubset).trans he).trans ?_
    refine (mul_le_mul_right (P.conditional t a _ (hP a)) _).trans ?_
    rw [mul_assoc d, ← mul_assoc (P.stake t a)]
    exact mul_le_mul_right (mul_le_of_le_one_left' (P.budget t a)) _

/-- Ville's inequality for history-dependent tests with countably many
choices, with initial capital `d` and target one. -/
theorem anytime (t : ℕ) {H : Set Ω} (hh : MeasurableSet[P.prior t] H) (d : ℝ≥0∞) :
    μ ({w | ∃ k, 1 ≤ d * P.score t k w} ∩ H) ≤ d * μ H := by
  let A := fun n => P.hits t n d ∩ H
  have hmono : Monotone A := by
    intro m n h w hw
    obtain ⟨⟨k,hk,hk'⟩,hH⟩ := hw
    exact ⟨⟨k,hk.trans h,hk'⟩,hH⟩
  have he : {w | ∃ k, 1 ≤ d * P.score t k w} ∩ H = ⋃ n, A n := by
    ext w
    simp only [A,hits,Set.mem_inter_iff,Set.mem_iUnion,Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨k,hk⟩,hH⟩ => ⟨k,⟨k,le_rfl,hk⟩,hH⟩,
      fun ⟨_,⟨k,_,hk⟩,hH⟩ => ⟨⟨k,hk⟩,hH⟩⟩
  rw [he, hmono.measure_iUnion]
  exact iSup_le fun n => P.finite_hits t n hh d

end Gacs.Predictable.Plan
