import Kpz.Profile.ScatterTest

/-!
# Classical charge observables

For Hermitian probes the trace of a probe times a plane is real. Taking
the real part in the definition also gives an observable for probes
that are not Hermitian.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory Kpz.CurrentBound
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.Scatter

variable {α d : Type} [Fintype α] [DecidableEq α] [Fintype d] [DecidableEq d] [Nonempty d]
  {ν : α → Measure (Plane d)} [∀ i, IsProbabilityMeasure (ν i)]
  {s : α → RowLabel} {I R : List α} {T : (α → Plane d) → α → Plane d}

/-- Sum of absolute coefficients of the real and imaginary entries. -/
def probeWeight (q : Matrix d d ℂ) : ℝ := ∑ i, ∑ j, (|(q i j).re| + |(q i j).im|)

lemma probeWeight_nonneg (q : Matrix d d ℂ) : 0 ≤ probeWeight q := by
  unfold probeWeight
  positivity

/-- Total width times the weight of the probe. -/
def chargeWeight (s : α → RowLabel) (q : Matrix d d ℂ) (L : List α) : ℝ :=
  (L.map fun k => (s k).r * probeWeight q).sum

/-- The observable of a classical list of labels. -/
def charge (s : α → RowLabel) (q : Matrix d d ℂ) (L : List α) (p : α → Plane d) : ℝ :=
  (L.map fun k => (s k).r * (trace (q * coord k p)).re).sum

lemma trace_real {q : Matrix d d ℂ} (hq : q.IsHermitian) (P : Plane d) :
    ((trace (q * P.val)).re : ℂ) = trace (q * P.val) := by
  have he : conj (trace (q * P.val)) = trace (q * P.val) := by
    rw [starRingEnd_apply, ← trace_conjTranspose, conjTranspose_mul, hq.eq,
      show P.valᴴ = P.val from P.property.isSelfAdjoint, trace_mul_comm]
  have hi := congrArg Complex.im he
  rw [Complex.conj_im] at hi
  apply Complex.ext
  · rfl
  rw [Complex.ofReal_im]
  linarith

lemma charge_eq_trace {q : Matrix d d ℂ} (hq : q.IsHermitian) (L : List α) (p : α → Plane d) :
    (charge s q L p : ℂ) =
      (L.map fun k => ((s k).r : ℂ) * trace (q * coord k p)).sum := by
  induction L with
  | nil => simp [charge]
  | cons k L ih =>
    change (((s k).r * (trace (q * coord k p)).re + charge s q L p : ℝ) : ℂ) = _
    rw [Complex.ofReal_add, ih, Complex.ofReal_mul, coord, trace_real hq (p k)]
    rfl

lemma chargeWeight_nonneg (s : α → RowLabel) (q : Matrix d d ℂ) (L : List α) :
    0 ≤ chargeWeight s q L := by
  induction L with
  | nil => exact le_rfl
  | cons k L ih => exact add_nonneg (mul_nonneg (s k).positive.le (probeWeight_nonneg _)) ih

lemma chargeWeight_bound (q : Matrix d d ℂ) {K : ℝ} {L : List α}
    (hK : ∀ k ∈ L, (s k).r ≤ K) :
    chargeWeight s q L ≤ (L.length : ℝ) * K * probeWeight q := by
  induction L with
  | nil => simp [chargeWeight]
  | cons i L ih =>
    have hw := mul_le_mul_of_nonneg_right (hK i (by simp)) (probeWeight_nonneg q)
    rw [List.length_cons, Nat.cast_succ, add_mul, one_mul, add_mul, add_comm]
    exact add_le_add hw (ih (fun j hj => hK j (List.mem_cons_of_mem i hj)))

lemma trace_test (hν : Invariant ν) (hs : Separated s I) (ht : Reorders s I R T)
    (hc : Continuous T) {k : α} (hk : k ∈ R) (q : Matrix d d ℂ) :
    Test ν (entryRate d R) (probeWeight q) (fun p => (trace (q * coord k (T p))).re) := by
  have he (i j : d) : Test ν (entryRate d R) (|(q i j).re| + |(q i j).im|)
      (fun p => (q i j * coord k (T p) j i).re) := by
    obtain ⟨hr, hi⟩ := entry_tests hν hs ht hc hk j i
    simpa only [Complex.mul_re, sub_eq_add_neg, neg_mul, abs_neg, mul_one] using
      (hr.mul (q i j).re).add (hi.mul (-(q i j).im))
  simp only [trace, diag_apply, Matrix.mul_apply, Complex.re_sum, probeWeight]
  exact Test.sum Finset.univ fun i _ => Test.sum Finset.univ fun j _ => he i j

theorem charge_test (hν : Invariant ν) (hs : Separated s I) (ht : Reorders s I R T)
    (hc : Continuous T) (q : Matrix d d ℂ) {L : List α} (hL : ∀ k ∈ L, k ∈ R) :
    Test ν (entryRate d R) (chargeWeight s q L) (charge s q L ∘ T) := by
  induction L with
  | nil => exact Test.zero
  | cons k L ih =>
    have h := (trace_test hν hs ht hc (hL k (by simp)) q).mul (s k).r
    rw [abs_of_pos (s k).positive] at h
    exact h.add (ih fun j hj => hL j (List.mem_cons_of_mem k hj))

lemma charge_test_id (hν : Invariant ν) (hs : Separated s I)
    (q : Matrix d d ℂ) {L : List α} (hL : ∀ k ∈ L, k ∈ I) :
    Test ν (entryRate d I) (chargeWeight s q L) (charge s q L) :=
  charge_test hν hs (Reorders.identity _ _) continuous_id q hL

end Kpz.Profile.Scatter
