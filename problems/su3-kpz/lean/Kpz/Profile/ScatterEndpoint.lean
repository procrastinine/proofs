import Kpz.Profile.ScatterPackets
import Kpz.Profile.ScatterLong

/-!
# The quantum endpoint charge

Contract the scaled rectangular generator with a Hermitian traceless
probe. The identity shift drops out. Summing over a list gives the
coherent vector error required by the correlation comparison.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory Kpz.CurrentBound
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {α d ι : Type} [Fintype α] [DecidableEq α] [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype ι] [DecidableEq ι] [Nonempty ι] {ν : α → Measure (Plane d)}
  [∀ i, IsProbabilityMeasure (ν i)] {s : α → RowLabel} {N B : ℝ}

/-- Contract an operator-valued matrix with a physical probe. -/
def contract (q : Matrix d d ℂ) (Z : Matrix d d (Matrix ι ι ℂ)) : Matrix ι ι ℂ :=
  ∑ i, ∑ j, q i j • Z j i

lemma contract_entry {q : Matrix d d ℂ} {Z : Matrix d d (Matrix ι ι ℂ)}
    {D : Matrix d d ℂ} {P : Matrix ι ι ℂ} {ε : ℝ} (he : 0 ≤ ε)
    (h : ApproxMatrix P Z D ε) :
    ApproxEntry P (contract q Z) (trace (q * D)) (probeWeight q * ε) := by
  simp only [contract, trace, diag_apply, Matrix.mul_apply, probeWeight, Finset.sum_mul]
  refine ApproxEntry.sum _ fun i _ => ApproxEntry.sum _ fun j _ => ?_
  exact ((h j i).smul (q i j)).mono
    (mul_le_mul_of_nonneg_right (Complex.norm_le_abs_re_add_abs_im _) he)

lemma trace_spin {q : Matrix d d ℂ} (htr : trace q = 0) (r : ℝ) (P : Plane d) :
    trace (q * spin r P) = (r : ℂ) * trace (q * P.val) := by
  rw [spin, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_smul,
    trace_sub, trace_smul, htr, smul_zero, sub_zero, smul_eq_mul]

variable {C : Coherent ι (α → Plane d) (Measure.pi ν)}
  {R : ∀ i, Rectangle ι d N (s i)} {q : Matrix d d ℂ}

/-- Sum of scaled auxiliary generators, indexed by the original labels. -/
def quantumCharge (R : ∀ i, Rectangle ι d N (s i)) (q : Matrix d d ℂ) (L : List α) :
    Matrix ι ι ℂ :=
  (L.map fun k => contract q (R k).Z).sum

lemma quantumCharge_approx (g : Geometry s B N) (hq : q.IsHermitian) (htr : trace q = 0)
    {p : α → Plane d} (h : ∀ i, (R i).moment C p (p i)) (L : List α) :
    ApproxEntry (C.proj p) (quantumCharge R q L) (charge s q L p : ℂ)
      ((L.length : ℝ) * (probeWeight q * rowError d N)) := by
  rw [charge_eq_trace hq]
  induction L with
  | nil =>
    simpa [quantumCharge] using ApproxEntry.scalar (C.proj p) 0
  | cons k L ih =>
    have he := contract_entry (q := q) (rowError_nonneg d N)
      ((R k).spin_approx g.scale_pos (g.unrounded k) (g.small k) (h k))
    rw [trace_spin htr] at he
    rw [List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact he.add ih

theorem Moments.endpoint (g : Geometry s B N) (m : Moments C R)
    (hq : q.IsHermitian) (htr : trace q = 0) {L : List α} (hl : L.Nodup) :
    Endpoint C s q (gateConstant q * B) N L (quantumCharge R q L) := by
  have hN := g.scale_pos
  have hd := (gateConstant_bounds q).2.1.trans (gateConstant_mul q g.one).2
  have hw := (gateConstant_bounds q).2.2.1.trans (gateConstant_mul q g.one).2
  have hd₀ := zero_le_one.trans (rowBound_one d)
  have hw₀ := probeWeight_nonneg q
  have hk₀ := hd₀.trans hd
  have he : (L.length : ℝ) * (probeWeight q * rowError d N) ≤
      amplitude (Fintype.card α) (gateConstant q * B) / Real.sqrt N := by
    rw [rowError, ← mul_div_assoc, ← mul_div_assoc, ← mul_assoc,
      amplitude]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact mul_le_mul (mul_le_mul (Nat.cast_le.mpr hl.length_le_card) hw hw₀
      (Nat.cast_nonneg _)) hd hd₀ (by positivity)
  unfold Endpoint
  rw [show amplitude (Fintype.card α) (gateConstant q * B) ^ 2 / N =
      (amplitude (Fintype.card α) (gateConstant q * B) / Real.sqrt N) ^ 2 by
        rw [div_pow, Real.sq_sqrt hN.le]]
  apply C.error_approx
  filter_upwards [ae_all_iff.mpr m] with p hp
  exact (quantumCharge_approx g hq htr hp L).mono he

end Kpz.Profile.Scatter
