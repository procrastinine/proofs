module

public import Mbl.Counting.BlockMemory
public import Mbl.Counting.BlockPairs
public import Mbl.Counting.BlockScale

/-!
# Cut transfers and the memory of the intervening block

The probability space can include the two measurements, observation
time and disorder. The hypotheses record the tracial marginals and
the charge balance between each pair of cuts. A finite sum of
connected correlations admits a lower bound involving only the
individual transfer probabilities.
-/

@[expose] public section

noncomputable section

namespace Mbl.Counting

open Finset MeasureTheory
open scoped BigOperators

namespace Block

variable {S Ω : Type*} [Fintype S] [MeasurableSpace Ω] {s : Site S}
    {m d q : ℕ} {P : Measure Ω} {a R : ℝ}

/-- Number of sites between two grid cuts at spacing d. -/
def distance (d : ℕ) (i j : Fin m) :=
  (max i.val j.val - min i.val j.val) * d

theorem distance_bounds (d : ℕ) (i j : Fin m) (h : i ≠ j) :
    d ≤ distance d i j ∧ distance d i j ≤ (m-1)*d := by
  unfold distance
  have hh : i.val ≠ j.val := fun he => h (Fin.ext he)
  constructor
  · exact Nat.le_mul_of_pos_left d (by omega)
  · exact Nat.mul_le_mul_right d (by omega)

/-- Initial and final charges are sums on the spatial block between
the two cuts. Only the absolute charge balance is required, so either
orientation of the ordered pair gives the same constraint. -/
structure Measurements (s : Site S) (P : Measure Ω) (m d : ℕ) where
  transfer : Fin m → Ω → ℝ
  initial : Fin m → Fin m → Ω → ℝ
  final : Fin m → Fin m → Ω → ℝ
  measurable : ∀ i, Measurable (transfer i)
  first_law : ∀ i j, i ≠ j → Marginal s (distance d i j) P (initial i j)
  last_law : ∀ i j, i ≠ j → Marginal s (distance d i j) P (final i j)
  balance : ∀ i j, i ≠ j → ∀ ω,
    |initial i j ω - final i j ω| = |transfer i ω - transfer j ω|

/-- Sum of connected correlations over ordered distinct cuts and all
angle differences on the finite grid. -/
def sumMemory (a : ℝ) (q : ℕ) (M : Fin m → Fin m → (ℝ → ℝ) → ℝ) :=
  ∑ i, ∑ j, if i = j then 0 else
    ∑ u ∈ range q, ∑ v ∈ range q, trig (M i j) (angle a q u v)

namespace Measurements

variable (b : Measurements s P m d)

/-- The bounded-transfer event at a single cut. -/
def event (R : ℝ) (i : Fin m) := {ω | |b.transfer i ω| ≤ R}

theorem measurable_event (R : ℝ) (i : Fin m) : MeasurableSet (b.event R i) :=
  measurableSet_le (continuous_abs.measurable.comp (b.measurable i)) measurable_const

/-- The measured connected correlation. -/
def memory (i j : Fin m) := connected P (b.initial i j) (b.final i j)

variable [IsProbabilityMeasure P]

/-- Each distinct pair contributes to the trigonometric test whenever
both transfers are bounded. -/
theorem pair (ha : 0 ≤ a) (ha' : a ≤ s.radius) (hR : a*(2*R) ≤ 1/2)
    (hq : 0 < q) (hd : 4*(q : ℝ)^2 ≤ d*a^2) (i j : Fin m) :
    (3/4 : ℝ)*q^2 * overlap P (b.event R) i j - 2*q ≤
      if i = j then 0 else ∑ u ∈ range q, ∑ v ∈ range q,
        trig (b.memory i j) (angle a q u v) := by
  unfold overlap
  split
  · rw [mul_zero,zero_sub]
    exact neg_nonpos.mpr (by positivity)
  next h =>
    have hn : 4*(q : ℝ)^2 ≤ distance d i j*a^2 :=
      hd.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (distance_bounds d i j h).1)
        (sq_nonneg _))
    refine grid_memory (b.first_law i j h) (b.last_law i j h) ha ha' hR hq hn
      ((b.measurable_event R i).inter (b.measurable_event R j)) ?_
    rintro ω ⟨hi,hj⟩
    rw [b.balance i j h ω,two_mul]
    exact (abs_sub _ _).trans (add_le_add hi hj)

/-- An affine lower bound in the individual cut probabilities. All
joint probabilities of transfer events have been eliminated. -/
theorem lower (ha : 0 ≤ a) (ha' : a ≤ s.radius) (hR : a*(2*R) ≤ 1/2)
    (hq : 0 < q) (hd : 4*(q : ℝ)^2 ≤ d*a^2) (z : ℝ) :
    (3/4 : ℝ)*q^2 * ((2*z-1) * (∑ i, P.real (b.event R i)) - z^2) -
      (m : ℝ)^2 * (2*q) ≤ sumMemory a q b.memory := by
  have ht := pair_bound (P := P) (b.measurable_event R) z
  refine le_trans ?_ (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    b.pair ha ha' hR hq hd i j)
  simp only [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 3/4*q^2)]

end Measurements
end Block

end Mbl.Counting
