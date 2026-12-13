import Gacs.Conditional

/-!
# Choosing tests from the history

At time `t` choose a test `a` using information available before the next
update. A success pays `stake t a` and a miss pays zero. Multiplying the
returns works if every stake times the corresponding conditional probability
bound is at most one. In particular the test and its price can change with
the past without moving random prices outside an expectation.
-/

open MeasureTheory
open scoped ENNReal
noncomputable section

namespace Gacs.Predictable

variable {Ω A : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The information available just before the trial is `prior t`.
The realized event is measurable before the following trial. -/
structure Plan (μ : Measure Ω) (A : Type*) where
  prior : ℕ → MeasurableSpace Ω
  incl : ∀ t, prior t ≤ (inferInstance : MeasurableSpace Ω)
  grow : ∀ t, prior t ≤ prior (t+1)
  event : ℕ → A → Set Ω
  cost : ℕ → A → ℝ≥0∞
  stake : ℕ → A → ℝ≥0∞
  choose : ℕ → Ω → A
  observed : ∀ t a, MeasurableSet[prior (t+1)] (event t a)
  known : ∀ t a, MeasurableSet[prior t] {w | choose t w = a}
  conditional : ∀ t a H, MeasurableSet[prior t] H → μ (event t a ∩ H) ≤ cost t a * μ H
  budget : ∀ t a, stake t a * cost t a ≤ 1

namespace Plan
variable (P : Plan μ A)

def score (t : ℕ) : ℕ → Ω → ℝ≥0∞
  | 0 => fun _ => 1
  | n+1 => fun w => (P.event t (P.choose t w)).indicator
    (fun v => P.stake t (P.choose t w) * score (t+1) n v) w

def part (t : ℕ) (H : Set Ω) (a : A) := H ∩ {w | P.choose t w = a}

theorem part_eq (t : ℕ) (H : Set Ω) : ⋃ a, P.part t H a = H := by
  ext w
  simp [part]

theorem part_disjoint (t : ℕ) (H : Set Ω) : Pairwise (Function.onFun Disjoint (P.part t H)) := by
  intro a b h
  exact Set.disjoint_left.mpr fun _ h₁ h₂ => h (h₁.2.symm.trans h₂.2)

theorem part_score (t n : ℕ) (H : Set Ω) (a : A) :
    Set.EqOn (P.score t (n+1))
      ((P.event t a).indicator fun w => P.stake t a * P.score (t+1) n w)
      (P.part t H a) := by
  intro w hw
  simp only [score, show P.choose t w = a from hw.2]

variable [Countable A]

theorem measurable (t n : ℕ) : Measurable (P.score t n) := by
  induction n generalizing t with
  | zero => exact measurable_const
  | succ n ih =>
    intro s hs
    rw [← P.part_eq t (P.score t (n+1) ⁻¹' s)]
    refine MeasurableSet.iUnion fun a => ?_
    have hm := ((measurable_const (a := P.stake t a)).mul (ih (t+1))).indicator
      (P.incl (t+1) _ (P.observed t a))
    have he : P.part t (P.score t (n+1) ⁻¹' s) a =
        ((P.event t a).indicator (fun w => P.stake t a * P.score (t+1) n w) ⁻¹' s) ∩
          {w | P.choose t w = a} := by
      ext w
      simp only [part,Set.mem_inter_iff,Set.mem_preimage,Set.mem_ofPred_eq]
      by_cases hw : P.choose t w = a <;> simp [hw, score]
    rw [he]
    exact (hm hs).inter (P.incl t _ (P.known t a))

/-- A normalized conditional product estimate, also when the horizon
contains arbitrary gaps and the choice of all future trials depends on
the current outcome. -/
theorem normalized (t n : ℕ) {H : Set Ω} (hh : MeasurableSet[P.prior t] H) :
    ∫⁻ w in H, P.score t n w ∂μ ≤ μ H := by
  induction n generalizing t H with
  | zero => simp [score]
  | succ n ih =>
    have hP (a : A) : MeasurableSet[P.prior t] (P.part t H a) :=
      hh.inter (P.known t a)
    have hm (a : A) := P.incl t _ (hP a)
    have hd := P.part_disjoint t H
    rw [← P.part_eq t H, lintegral_iUnion hm hd, measure_iUnion hd hm]
    refine tsum_le_tsum fun a => ?_
    have he := P.observed t a
    rw [setLIntegral_congr_fun (hm a) (P.part_score t n H a),
      setLIntegral_indicator (P.incl (t+1) _ he),
      lintegral_const_mul _ (P.measurable (t+1) n)]
    have h₀ := ih (t+1) (he.inter (P.grow t _ (hP a)))
    exact (mul_le_mul_right (h₀.trans (P.conditional t a _ (hP a))) _).trans
      (by rw [← mul_assoc]; exact mul_le_of_le_one_left' (P.budget t a))

end Plan
end Gacs.Predictable
