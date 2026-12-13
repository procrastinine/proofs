import Kpz.Profile.ScatterSpectator
import Kpz.Profile.ScatterParameter

/-!
# Local hypotheses for a list of rectangular generators

The geometric scale B bounds inverse widths and inverse separations.
The first moment of each generator is specified only almost everywhere
for the invariant law, so the support may consist of planes of a fixed
rank at each label.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {α d ι : Type} [Fintype α] [DecidableEq α] [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype ι] [DecidableEq ι] [Nonempty ι] {ν : α → Measure (Plane d)}
  [∀ i, IsProbabilityMeasure (ν i)] {s : α → RowLabel} {N B : ℝ}

/-- The widths used in the small-width part of the phase comparison. -/
structure Geometry (s : α → RowLabel) (B N : ℝ) : Prop where
  one : 1 ≤ B
  scale : B ≤ N
  small : ∀ i, (s i).r ≤ 1
  wide : ∀ i, 1 ≤ B * (s i).r
  gap : ∀ i j, i ≠ j → 1 ≤ B * |(s j).v - (s i).v|

namespace Geometry

variable (h : Geometry s B N)
include h

lemma positive : 0 < B := zero_lt_one.trans_le h.one

lemma scale_one : 1 ≤ N := h.one.trans h.scale

lemma scale_pos : 0 < N := zero_lt_one.trans_le h.scale_one

lemma unrounded (i : α) : 1 ≤ N * (s i).r :=
  (h.wide i).trans (mul_le_mul_of_nonneg_right h.scale (s i).positive.le)

lemma distinct {i j : α} (hij : i ≠ j) : (s i).v ≠ (s j).v := by
  intro he
  have hg := h.gap i j hij
  rw [he, sub_self, abs_zero, mul_zero] at hg
  exact (by norm_num : ¬ (1 : ℝ) ≤ 0) hg

lemma separated {I : List α} (hl : I.Nodup) : Separated s I :=
  List.Pairwise.imp (fun {_ _} hne => h.distinct hne) hl

end Geometry

variable {C : Coherent ι (α → Plane d) (Measure.pi ν)}
  {R : ∀ i, Rectangle ι d N (s i)}

/-- First moments of the generators on a common coherent frame. -/
def Moments (C : Coherent ι (α → Plane d) (Measure.pi ν))
    (R : ∀ i, Rectangle ι d N (s i)) : Prop :=
  ∀ i, ∀ᵐ p ∂Measure.pi ν, (R i).moment C p (p i)

/-- A unitary on the auxiliary register whose only algebraic requirements
are the exchange equation and commutation with the untouched generators. -/
structure QuantumExchange (R : ∀ i, Rectangle ι d N (s i)) (i j : α)
    (U : Matrix ι ι ℂ) : Prop where
  exchange : RLL U (R i) (R j)
  spectator : ∀ k, k ≠ i → k ≠ j → Intertwines U (R k).Z (R k).Z

variable {U : Matrix ι ι ℂ} {i j : α}

lemma QuantumExchange.root (h : QuantumExchange R i j U) (g : Geometry s B N)
    (m : Moments C R) (q : Matrix d d ℂ) :
    C.realizes U (fun p => input (s i) (s j) (coord i p) (coord j p))
      (fun p => value (s i) (s j) (coord i p) (coord j p))
      (rootScale (s i) (s j) ^ 2 * (gateConstant q * B / N)) := by
  have ht := h.exchange.all (s i).lower
  have hs := rootScale_one (s i) (s j)
  have h₁ := own_shift (s i) (s j) (g.small i)
  have h₂ := lower_shift (s i) (s j) (g.small i)
  refine C.realizes_of_entries ht ?_ ?_ (root_cost q g.one g.scale_pos _)
  · filter_upwards [m i, m j] with p hi hj
    exact ((R i).factor_approx _ g.scale_pos (g.unrounded i) (g.small i) hi).mul
      ((R j).factor_approx _ g.scale_pos (g.unrounded j) (g.small j) hj)
      ((R i).factor_bound hs h₁ g.scale_one (g.small i) (p i))
      ((R j).factor_bound hs h₂ g.scale_one (g.small j) (p j))
  filter_upwards [m i, m j] with p hi hj
  exact ((R j).factor_approx _ g.scale_pos (g.unrounded j) (g.small j) hj).mul
    ((R i).factor_approx _ g.scale_pos (g.unrounded i) (g.small i) hi)
    ((R j).factor_bound hs h₂ g.scale_one (g.small j) (p j))
    ((R i).factor_bound hs h₁ g.scale_one (g.small i) (p i))

lemma QuantumExchange.linear (h : QuantumExchange R i j U) (g : Geometry s B N)
    (m : Moments C R) (q : Matrix d d ℂ) :
    C.realizes U (fun p => slope (s i) (s j) (coord i p) (coord j p))
      (fun p => slope (s i) (s j) (coord i p) (coord j p)) (gateConstant q * B / N) := by
  have ha : ∀ᵐ p ∂Measure.pi ν, ApproxMatrix (C.proj p)
      ((R j).factor 0 + (R i).factor 0) (slope (s i) (s j) (coord i p) (coord j p))
      (rowError d N + rowError d N) := by
    filter_upwards [m i, m j] with p hi hj
    exact ((R j).factor_approx _ g.scale_pos (g.unrounded j) (g.small j) hj).add
      ((R i).factor_approx _ g.scale_pos (g.unrounded i) (g.small i) hi)
  exact C.realizes_of_entries h.exchange.slope ha ha (slope_cost q g.one g.scale_pos)

lemma QuantumExchange.unchanged (h : QuantumExchange R i j U) (g : Geometry s B N)
    (m : Moments C R) (q : Matrix d d ℂ) (k : α) (hi : k ≠ i) (hj : k ≠ j) :
    C.realizes U (coord k) (coord k) (gateConstant q * B / N) := by
  have ha : ∀ᵐ p ∂Measure.pi ν, ApproxMatrix (C.proj p) (R k).recovered (coord k p)
      (rowBound d * Real.sqrt (B / N)) := by
    filter_upwards [m k] with p hp
    exact (R k).recovered_approx g.scale_pos (g.unrounded k) g.positive.le (g.wide k) hp
  exact C.realizes_of_entries ((R k).recovered_intertwines (h.spectator k hi hj))
    ha ha (spectator_cost q g.one g.scale_pos)

theorem QuantumExchange.gate_tests {J : Interchange ι (α → Plane d) (Measure.pi ν)}
    (h : QuantumExchange R i j J.U) (g : Geometry s B N) (m : Moments C R) (q : Matrix d d ℂ)
    (hij : i ≠ j) (ht : J.T = step s i j (g.distinct hij)) :
    GateTests C J s i j (gateConstant q * B) (gateConstant q * B / N) := by
  have hk := (gateConstant_mul q g.one).1
  exact ⟨(g.wide i).trans (mul_le_mul_of_nonneg_right hk (s i).positive.le),
    (g.wide j).trans (mul_le_mul_of_nonneg_right hk (s j).positive.le),
    (g.gap i j hij).trans (mul_le_mul_of_nonneg_right hk (abs_nonneg _)), ⟨_, ht⟩,
    h.root g m q, h.linear g m q, h.unchanged g m q⟩

end Kpz.Profile.Scatter
