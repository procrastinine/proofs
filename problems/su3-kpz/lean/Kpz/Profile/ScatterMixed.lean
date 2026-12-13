import Kpz.Profile.ScatterRectangular

/-!
# Mixed and single traces for thin rectangles

The error is estimated before taking the real part. Consequently the
same comparison applies to the signed covariance and to the imaginary
part of the quantum trace. For the second moment a single charge sum
is used on both sides of the trace.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory Kpz.Rows.Gate Kpz.Profile.Interchange
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {α d ι : Type} [Fintype α] [DecidableEq α] [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype ι] [DecidableEq ι] [Nonempty ι] {ν : α → Measure (Plane d)}
  [∀ i, IsProbabilityMeasure (ν i)] {s : α → RowLabel} {N B : ℝ}
  {C : Coherent ι (α → Plane d) (Measure.pi ν)}
  {R : ∀ i, Rectangle ι d N (s i)} {q : Matrix d d ℂ} {L M : List α}
  {T : (α → Plane d) → α → Plane d}

/-- Absolute size of the classical two-list cost. Only the width upper
bound enters, so there is no loss from a near collision. -/
lemma classicalCost_size (hν : Invariant ν) (hs : Separated s (L ++ M))
    (hw : ∀ i, (s i).r ≤ 1) (q : Matrix d d ℂ) (T : (α → Plane d) → α → Plane d) :
    |classicalCost ν s q L M T| ≤
      ((L.length + M.length : ℕ) * probeWeight q) ^ 2 / 2 := by
  have hl := (charge_test_id hν hs q (L := L) fun _ h => List.mem_append_left _ h).bound
  have hm := (charge_test_id hν hs q (L := M) fun _ h => List.mem_append_right _ h).bound
  have h₁ := chargeWeight_bound (s := s) (L := L) q (fun k _ => hw k)
  have h₂ := chargeWeight_bound (s := s) (L := M) q (fun k _ => hw k)
  rw [abs_of_nonneg classicalCost_nonneg, classicalCost]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  let W := ((L.length + M.length : ℕ) * probeWeight q)
  refine le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (integrable_const (W ^ 2)) ?_) (by simp [W])
  refine Filter.Eventually.of_forall fun p => ?_
  have he : |charge s q L (T p) - charge s q M p| ≤ W := by
    refine (abs_sub _ _).trans ((add_le_add ((hl _).trans h₁) ((hm _).trans h₂)).trans_eq ?_)
    simp [W, add_mul]
  exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) he 2)

/-- The complex quantum covariance, before polarization. -/
def quantumMixed (U A H : Matrix ι ι ℂ) : ℂ := tauA (Uᴴ * A * U * H)

/-- The classical mixed covariance as a complex number with zero
imaginary part. -/
def classicalMixed (ν : α → Measure (Plane d)) [∀ i, IsProbabilityMeasure (ν i)]
    (s : α → RowLabel) (q : Matrix d d ℂ) (L M : List α)
    (T : (α → Plane d) → α → Plane d) : ℂ :=
  ((∫ p, charge s q L (T p) * charge s q M p ∂Measure.pi ν : ℝ) : ℂ)

lemma classicalMixed_self :
    classicalMixed ν s q L L id =
      ((∫ p, charge s q L p ^ 2 ∂Measure.pi ν : ℝ) : ℂ) := by
  simp only [classicalMixed, id_eq, sq]

variable (U : α → α → unitaryGroup ι ℂ)

theorem rectangular_mixed (hν : Invariant ν) (g : Geometry s B N) (m : Moments C R)
    (hl : (L ++ M).Nodup) (hp : Reorders s (L ++ M) (M ++ L) T)
    (hq : q.IsHermitian) (htr : trace q = 0)
    (hU : ∀ i ∈ L, ∀ j ∈ M, QuantumExchange R i j (U i j).val) :
    ‖quantumMixed (blockUnitary U L M) (quantumCharge R q L) (quantumCharge R q M) -
      classicalMixed ν s q L M T‖ ≤
      costConstant q / 2 * (1 + (Fintype.card α : ℝ)) ^ 14 * B ^ 15 * N ^ (-(1 : ℝ) / 6) := by
  have hk := g.one.trans (gateConstant_mul q g.one).1
  have hw := (gateConstant_bounds q).2.2.1.trans (gateConstant_mul q g.one).2
  have h := block_correlation C _ hν (g.separated hl) hp hk g.scale_one hw
    (fun k _ => (g.small k).trans hk) (m.endpoint g hq htr hl.of_append_left)
    (m.endpoint g hq htr hl.of_append_right) (coupled_tests U hν g m hl q hU)
  dsimp only at h
  rw [coupled_block] at h
  exact h.trans_eq (by unfold costConstant correlationRate; ring)

theorem rectangular_single (hν : Invariant ν) (g : Geometry s B N) (m : Moments C R)
    (hl : L.Nodup) (hq : q.IsHermitian) (htr : trace q = 0) :
    ‖tauA (quantumCharge R q L * quantumCharge R q L) - classicalMixed ν s q L L id‖ ≤
      costConstant q / 2 * (1 + (Fintype.card α : ℝ)) ^ 14 * B ^ 15 * N ^ (-(1 : ℝ) / 6) := by
  have hk := g.one.trans (gateConstant_mul q g.one).1
  have hw := (gateConstant_bounds q).2.2.1.trans (gateConstant_mul q g.one).2
  have h := single_correlation C hν (g.separated hl) hk g.scale_one hw
    (fun k _ => (g.small k).trans hk) (m.endpoint g hq htr hl)
  rw [classicalMixed_self]
  exact h.trans_eq (by unfold costConstant correlationRate; ring)

end Kpz.Profile.Scatter
