module

public import Mbl.Intervals.LossTail

/-!
# Paying for all lists on the same interval

Coding lengths are positive integers. A singleton uses the root
length as its coding length. A pruned tree uses the sum of lengths
above its stops. These two families can be counted separately and
then added without changing the exponential rate.
-/

@[expose] public section

noncomputable section

namespace Mbl.Intervals

open MeasureTheory Finset Mbl.Probability.Front
open scoped Topology

namespace Lists

/-- T represents pA, B the cell length and L the cost of one row
in the joint probability bound. The constants d and q bound the
logarithmic number of tests and the number of rows respectively.
U covers the loss per row, and C multiplies the test thresholds. -/
structure Parameters where
  T : ℝ
  B : ℝ
  β : ℝ
  L : ℝ
  U : ℝ
  d : ℝ
  q : ℝ
  C : ℝ
  cells : 1 ≤ B
  strong : B ≤ T
  exponent : 0 < β
  row : 0 ≤ L
  target : T ≤ U
  cost : overhead β L ≤ U
  codes : 0 ≤ d
  scale : 1 ≤ q
  lengths : (10 + d)*q ≤ β/2 * C
  rows : 24 + q ≤ β/2 * C

/-- A tested list of actual denominators. -/
structure Test (Ω : Type*) where
  count : ℕ
  denominator : Fin count → Ω → ℝ
  threshold : ℝ

variable {Ω : Type*} {p : Parameters} {W k : ℕ}

/-- The positive coding length k controls both the root scale and
the number of logarithmic losses that need to be paid for. -/
def Test.Admissible (t : Test Ω) (p : Parameters) (W k : ℕ) : Prop :=
  ∃ r z : ℝ, 0 ≤ r ∧ 1 ≤ z ∧ W ≤ p.q*r ∧ k ≤ p.q*r ∧
    t.count ≤ p.q*z ∧ p.C * (p.B*r + p.U*z) ≤ t.threshold

/-- Single-denominator tests use the step length r in the part
of the threshold that scales with the cell size. -/
lemma Test.singleton (t : Test Ω) (h : t.count = 1) {r : ℕ}
    (hw : W ≤ p.q*r) (ht : p.C * (p.B*r + p.U) ≤ t.threshold) :
    t.Admissible p W W :=
  ⟨r,1,by positivity,le_rfl,hw,hw,by simpa [h] using p.scale,by simpa using ht⟩

/-- For pruned tests one may charge all terms to the coding length. -/
lemma Test.pruned (t : Test Ω) (hk : 1 ≤ k)
    (hw : W ≤ p.q*k) (hn : t.count ≤ p.q*k)
    (ht : p.C * (p.B+p.U) * k ≤ t.threshold) : t.Admissible p W k := by
  refine ⟨k,k,by positivity,by exact_mod_cast hk,hw,?_,hn,?_⟩
  · exact le_mul_of_one_le_left (Nat.cast_nonneg _) p.scale
  · rwa [← add_mul,← mul_assoc]

/-- The part of the test threshold remaining after paying the
per-row overhead covers the number of tests, the local failure
target and the summable tail over coding lengths. -/
lemma Test.Admissible.payment {t : Test Ω} (h : t.Admissible p W k) :
    overhead p.β p.L * t.count - p.β/2 * t.threshold ≤
      (-24*p.T-8*p.B*W) - (p.d*p.B+2)*k := by
  obtain ⟨r,z,hr,hz,hw,hk,hn,ht⟩ := h
  have hB := zero_le_one.trans p.cells
  have hU := (hB.trans p.strong).trans p.target
  have hq := zero_le_one.trans p.scale
  have hpay := mul_le_mul_of_nonneg_left ht (half_pos p.exponent).le
  rw [← mul_assoc, mul_add] at hpay
  have h₁ : 8*p.B*W + (p.d*p.B+2)*k ≤ (p.β/2*p.C) * (p.B*r) := by
    have ha := add_le_add
      (mul_le_mul_of_nonneg_left hw (show 0 ≤ 8*p.B by positivity))
      (mul_le_mul_of_nonneg_left hk
        (add_nonneg (mul_nonneg p.codes hB) (by norm_num : (0 : ℝ) ≤ 2)))
    have hb := mul_le_mul_of_nonneg_right p.lengths (mul_nonneg hB hr)
    linarith [mul_le_mul_of_nonneg_right p.cells (mul_nonneg hq hr)]
  have h₂ : 24*p.T + overhead p.β p.L * t.count ≤ (p.β/2*p.C) * (p.U*z) := by
    have ha := mul_le_mul p.cost hn (Nat.cast_nonneg _) hU
    have hb := mul_le_mul_of_nonneg_right p.rows (mul_nonneg hU (zero_le_one.trans hz))
    linarith [p.target.trans (le_mul_of_one_le_right hU hz)]
  linarith

/-- Prior success followed by failure of the specified test. -/
def Test.failure (t : Test Ω) (D : Set Ω) : Set Ω :=
  D ∩ {ω | excess (fun i => t.denominator i ω) t.threshold}

variable {X : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {σ : X → MeasurableSpace Ω} {J : Set X} {D : Set Ω}

theorem Test.bound {t : Test Ω} (ha : t.Admissible p W k)
    (hj : Joint σ P J D t.denominator p.β p.L) :
    LocalUpper σ P J (t.failure D)
      (Real.exp ((-24*p.T-8*p.B*W) - (p.d*p.B+2)*k)) := by
  refine (hj.tail p.row p.exponent t.threshold).mono ?_
  rw [Fintype.card_fin]
  exact Real.exp_le_exp.mpr ha.payment

end Lists

end Mbl.Intervals
