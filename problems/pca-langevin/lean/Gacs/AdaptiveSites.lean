import Gacs.PredictableMaximum

/-!
# Adaptive fault queries in the conditional model

After seeing the entire past, including the current input row, select any
finite set of sites for the next update. Empty choices allow arbitrary
waiting. The chance to collect at least `k` violations before a single
selected update is correct is at most `ε^k`. There is no time cutoff.
-/

open MeasureTheory Finset
open scoped ENNReal
noncomputable section
namespace Gacs

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]
    {f : Rule S} {ε : ℝ≥0∞} {μ : Measure (History ℤ S)} [IsFiniteMeasure μ]

theorem faultyAt_past (f : Rule S) (t : ℕ) (I : Finset ℤ) :
    MeasurableSet[past (t+2)] (faultyAt f t I) := by
  refine measurableSet_past_of_dependsBefore ?_ ?_
  · simp only [faultyAt, Set.ofPred_forall]
    exact I.measurableSet_biInter fun x _ => measurableSet_violated f t x
  · intro η ν he h x hx
    change ν (t+1) x ≠ f.step (ν t) x
    rw [← he (t+1) (by omega),← he t (by omega)]
    exact h x hx

def PredictableSites (I : ℕ → History ℤ S → Finset ℤ) :=
  ∀ t a, MeasurableSet[past (t+1)] {η | I t η = a}

variable {I : ℕ → History ℤ S → Finset ℤ}

def GacsPerturbation.plan (h : GacsPerturbation f ε μ) (hi : PredictableSites I) :
    Predictable.Plan μ (Finset ℤ) where
  prior t := past (t+1)
  incl _ _ hh := (MeasurableSet.of_past hh).1
  grow _ _ := measurableSet_past_succ
  event := faultyAt f
  cost _ a := ε ^ a.card
  stake _ a := (ε ^ a.card)⁻¹
  choose := I
  observed := faultyAt_past f
  known := hi
  conditional t a _ := h.fullPast t a
  budget _ _ := ENNReal.inv_mul_le_one _

theorem GacsPerturbation.plan_score (h : GacsPerturbation f ε μ) (hi : PredictableSites I)
    (η : History ℤ S) (t n : ℕ)
    (he : ∀ j < n, η ∈ faultyAt f (t+j) (I (t+j) η)) :
    (h.plan hi).score t n η = (ε^(∑ j ∈ range n, (I (t+j) η).card))⁻¹ := by
  induction n generalizing t with
  | zero => simp [Predictable.Plan.score]
  | succ n ih =>
    have h₀ : η ∈ faultyAt f t (I t η) := he 0 (by omega)
    have hn (j : ℕ) (hj : j < n) : η ∈ faultyAt f (t+1+j) (I (t+1+j) η) := by
      rw [show t+1+j = t+(j+1) by omega]
      exact he _ (by omega)
    change (faultyAt f t (I t η)).indicator
      (fun v => (ε ^ (I t η).card)⁻¹ * (h.plan hi).score (t+1) n v) η = _
    rw [Set.indicator_of_mem h₀]
    simp only [ih _ hn,sum_range_succ', Nat.add_zero, ENNReal.inv_pow]
    rw [pow_add]
    rw [mul_comm]
    congr 1
    apply congrArg (fun k => ε⁻¹ ^ k)
    apply sum_congr rfl
    intro j _
    rw [show t+1+j = t+(j+1) by omega]

/-- Uniform conditional bound for a predictable sequence of finite queries.
The number, times, and locations of the required failures may all be random. -/
theorem GacsPerturbation.adaptive (h : GacsPerturbation f ε μ) (hi : PredictableSites I)
    (hε : 0 < ε) (he : ε ≤ 1) (t k : ℕ)
    {H : Set (History ℤ S)} (hH : MeasurableSet[past (t+1)] H) :
    μ ({η | ∃ n, k ≤ (∑ j ∈ range n, (I (t+j) η).card) ∧
      ∀ j < n, η ∈ faultyAt f (t+j) (I (t+j) η)} ∩ H) ≤ ε ^ k * μ H := by
  refine (measure_mono (Set.inter_subset_inter ?_ Set.Subset.rfl)).trans
    ((h.plan hi).anytime t hH (ε ^ k))
  rintro η ⟨n,hk,hη⟩
  refine ⟨n,?_⟩
  rw [h.plan_score hi η t n hη]
  let l := ∑ j ∈ range n, (I (t+j) η).card
  calc
    1 = ε ^ l * (ε ^ l)⁻¹ := (ENNReal.mul_inv_cancel (pow_ne_zero _ hε.ne')
      (ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top he))).symm
    _ ≤ _ := mul_le_mul_left (pow_le_pow_of_le_one zero_le he hk) _

end Gacs
