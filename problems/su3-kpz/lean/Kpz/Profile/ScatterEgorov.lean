import Kpz.Profile.ScatterScale
import Kpz.Profile.ScatterPhase

/-!
# Polynomial charge comparison for arbitrary rectangular widths

For inverse widths, widths and inverse rapidity separation bounded by B,
the mixed and single trace errors are bounded by C(d)(1+m)¹⁴ B³² N⁻¹ᐟ⁶.
The unitary and the coherent spin representation enter only through
exact identities, stated in the hypotheses. No restriction on the
absolute rapidities is needed.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory Kpz.CurrentBound Kpz.Lax Kpz.Rows.Gate
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {α d ι : Type} [Fintype α] [DecidableEq α] [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype ι] [DecidableEq ι] [Nonempty ι] {ν : α → Measure (Plane d)}
  [∀ i, IsProbabilityMeasure (ν i)] {s : α → RowLabel} {N B : ℝ}
  {C : Coherent ι (α → Plane d) (Measure.pi ν)}
  {R : ∀ i, Rectangle ι d N (s i)} {q : Matrix d d ℂ} {L M : List α}
  {T : (α → Plane d) → α → Plane d}

/-- A crude uniform bound sufficient to remove the probe from the
constant for normalized Hermitian observables. -/
lemma normalized_probe (hq : q.IsHermitian)
    (hnorm : (trace (q * q)).re = Fintype.card d) :
    probeWeight q ≤ 2 * (Fintype.card d : ℝ) ^ 3 := by
  have hd : (1 : ℝ) ≤ Fintype.card d := by exact_mod_cast Fintype.card_pos (α := d)
  have hs : (∑ i, ∑ j, ‖q i j‖ ^ 2) = (Fintype.card d : ℝ) := by
    rw [← hr_sq_sum, hr_eq_hn, hn_sq, hq.eq, hnorm]
  have he (i j : d) : ‖q i j‖ ≤ Fintype.card d := by
    have ht : ‖q i j‖ ^ 2 ≤ (Fintype.card d : ℝ) := by
      rw [← hs]
      exact (Finset.single_le_sum (f := fun j => ‖q i j‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun i => ∑ j, ‖q i j‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    nlinarith
  calc
    _ ≤ ∑ _ : d, ∑ _ : d, 2 * (Fintype.card d : ℝ) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [two_mul]
      exact add_le_add ((Complex.abs_re_le_norm _).trans (he i j))
        ((Complex.abs_im_le_norm _).trans (he i j))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

def dimensionConstant (d : Type) [Fintype d] [DecidableEq d] [Nonempty d] :=
  9 * comparisonConstant d ^ 3 *
    (gateConstant (0 : Matrix d d ℂ) + 2 * (Fintype.card d : ℝ) ^ 3) ^ 15

lemma costConstant_le (hq : q.IsHermitian) (hnorm : (trace (q * q)).re = Fintype.card d) :
    costConstant q / 2 ≤ dimensionConstant d := by
  have he : gateConstant q ≤ gateConstant (0 : Matrix d d ℂ) + 2 * (Fintype.card d : ℝ) ^ 3 := by
    have h := normalized_probe hq hnorm
    have h₀ := probeWeight_nonneg (0 : Matrix d d ℂ)
    unfold gateConstant
    linarith
  have h₁ := zero_le_one.trans (comparisonConstant_one d)
  have h₂ := zero_le_one.trans (gateConstant_one q)
  unfold costConstant dimensionConstant
  rw [show 18 * comparisonConstant d ^ 3 * gateConstant q ^ 15 / 2 =
    9 * comparisonConstant d ^ 3 * gateConstant q ^ 15 by ring]
  gcongr

/-- Mixed moment for a block interchange. Every label occurs at most
once. The matrix assumptions concern individual rows and pairs only. -/
theorem long_mixed (U : α → α → unitaryGroup ι ℂ)
    (hν : Invariant ν) (m : Moments C R) (hl : (L ++ M).Nodup)
    (hp : Reorders s (L ++ M) (M ++ L) T)
    (hB : 1 ≤ B) (hN : B ≤ N)
    (hu : ∀ i, (s i).r ≤ B) (hw : ∀ i, 1 ≤ B * (s i).r)
    (hg : ∀ i j, i ≠ j → 1 ≤ B * |(s j).v - (s i).v|)
    (hq : q.IsHermitian) (htr : trace q = 0) (hnorm : (trace (q * q)).re = Fintype.card d)
    (hU : ∀ i ∈ L, ∀ j ∈ M, QuantumExchange R i j (U i j).val) :
    ‖quantumMixed (blockUnitary U L M) (quantumCharge R q L) (quantumCharge R q M) -
      classicalMixed ν s q L M T‖ ≤
      dimensionConstant d * (1 + (Fintype.card α : ℝ)) ^ 14 * B ^ 32 * N ^ (-(1 : ℝ) / 6) := by
  have hb := zero_lt_one.trans_le hB
  have hn := hb.trans_le hN
  have h := rectangular_mixed U hν (rescaled_geometry hB hN hu hw hg)
    (m.rescaled hb) hl (hp.rescale_all hb) hq htr
    (fun i hi j hj => (hU i hi j hj).rescaled hb)
  refine (compare_rescaled hB hN (blockUnitary U L M) h).trans ?_
  gcongr
  exact costConstant_le hq hnorm

/-- The single-list comparison does not require intertwiners. -/
theorem long_single (hν : Invariant ν) (m : Moments C R) (hl : L.Nodup)
    (hB : 1 ≤ B) (hN : B ≤ N)
    (hu : ∀ i, (s i).r ≤ B) (hw : ∀ i, 1 ≤ B * (s i).r)
    (hg : ∀ i j, i ≠ j → 1 ≤ B * |(s j).v - (s i).v|)
    (hq : q.IsHermitian) (htr : trace q = 0) (hnorm : (trace (q * q)).re = Fintype.card d) :
    ‖tauA (quantumCharge R q L * quantumCharge R q L) -
      ((∫ p, charge s q L p ^ 2 ∂Measure.pi ν : ℝ) : ℂ)‖ ≤
      dimensionConstant d * (1 + (Fintype.card α : ℝ)) ^ 14 * B ^ 32 * N ^ (-(1 : ℝ) / 6) := by
  have hb := zero_lt_one.trans_le hB
  have hn := hb.trans_le hN
  have h := rectangular_single hν (rescaled_geometry hB hN hu hw hg)
    (m.rescaled hb) hl hq htr
  have he := compare_rescaled (R := R) (L := L) (M := L) (ν := ν) (q := q) (T := id)
    hB hN 1 (by simpa only [quantumMixed, conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using h)
  simp only [classicalMixed_self, quantumMixed, conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at he
  refine he.trans ?_
  gcongr
  exact costConstant_le hq hnorm

end Kpz.Profile.Scatter
