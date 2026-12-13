import Kpz.Profile.ScatterGaugeMarks
import Kpz.Profile.ScatterGaugePair
import Kpz.Profile.ScatterTransport

/-!
# From scalar charge tests to the matrix correlation

An orthonormal set of traceless Hermitian probes recovers the full
matrix pairing on anti-Hermitian spins. In particular, the squared
operator norm needed for the relative rotation is controlled by the
sum of the scalar squared distances.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Matrix MeasureTheory Kpz.CurrentBound Kpz.LaxFamily
open scoped ComplexConjugate Matrix.Norms.L2Operator
namespace Kpz.Profile.Gauge
open Scatter Cut

variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {X Y q : Matrix (Fin d) (Fin d) ℂ}

def colour (q : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ →L[ℝ] ℝ where
  toFun M := (trace (q * M)).im
  map_add' _ _ := by rw [Matrix.mul_add,trace_add,Complex.add_im]
  map_smul' a x := by
    rw [Matrix.mul_smul,trace_smul,Complex.real_smul]
    exact Complex.im_ofReal_mul _ _
  cont := Complex.continuous_im.comp (continuous_const.matrix_mul continuous_id).matrix_trace

def averageTrace (S : Kpz.LaxFamily.Setting n d) : Matrix (Fin d) (Fin d) ℂ →L[ℝ] ℝ where
  toFun M := -(trace M).re/(2*S.V.cT*n)
  map_add' _ _ := by rw [trace_add,Complex.add_re]; ring
  map_smul' a x := by
    rw [trace_smul,Complex.real_smul,Complex.re_ofReal_mul,RingHom.id_apply,smul_eq_mul]
    ring
  cont := (Complex.continuous_re.comp continuous_id.matrix_trace).neg.div_const _

lemma averageTrace_cyclic (S : Kpz.LaxFamily.Setting n d) : Cyclic (averageTrace S) := by
  intro X Y
  change -(trace (X * Y)).re / _ = -(trace (Y * X)).re / _
  rw [trace_mul_comm]

def probe (S : Kpz.LaxFamily.Setting n d) (i : Fin n) := normalizedProbe (S.V.T i)

lemma probe_trace (S : Kpz.LaxFamily.Setting n d) (i : Fin n) :
    trace (probe S i) = 0 := by
  rw [probe,normalizedProbe,trace_smul,S.V.trace_T,smul_zero]

lemma real_part_zero (hq : qᴴ = q) (hx : Xᴴ = -X) : (trace (q*X)).re = 0 := by
  have hh : conj (trace (q*X)) = -(trace (q*X)) := by
    rw [starRingEnd_apply,← trace_conjTranspose,conjTranspose_mul,hq,hx,Matrix.neg_mul,
      trace_neg,trace_mul_comm]
  have ht := congrArg Complex.re hh
  rw [Complex.conj_re,Complex.neg_re] at ht
  linarith

lemma colour_pair (S : Kpz.LaxFamily.Setting n d) (i : Fin n)
    (X Y : Matrix (Fin d) (Fin d) ℂ) :
    S.V.cT * (colour (probe S i) X * colour (probe S i) Y) =
      (trace (S.V.T i * X)).im * (trace (S.V.T i * Y)).im := by
  have he (A : Matrix (Fin d) (Fin d) ℂ) :
      colour (probe S i) A =
        (Real.sqrt S.V.cT)⁻¹ * (trace (S.V.T i*A)).im := by
    change (trace (probe S i*A)).im = _
    rw [probe,normalizedProbe,(Optical.basis_charge S i).1,Matrix.smul_mul,
      trace_smul,smul_eq_mul,← Complex.ofReal_inv,Complex.im_ofReal_mul]
  rw [he,he,mul_mul_mul_comm,← sq,inv_pow,Real.sq_sqrt S.cV_pos.le,← mul_assoc,
    mul_inv_cancel₀ S.cV_pos.ne',one_mul]

lemma colour_total (hS : IsDefiningSU S) (hx : Xᴴ = -X) (ht : trace X = 0)
    (Y : Matrix (Fin d) (Fin d) ℂ) :
    -(trace (X*Y)).re =
      2*S.V.cT * ∑ i, colour (probe S i) X * colour (probe S i) Y := by
  conv_lhs => rw [hS.complete X ht]
  rw [Finset.sum_mul,trace_sum,Complex.re_sum,← Finset.sum_neg_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mul,trace_smul,smul_eq_mul,mul_assoc (2:ℝ),colour_pair]
  simp [Complex.mul_re,Complex.mul_im,real_part_zero (S.V.herm i) hx,mul_assoc]

theorem colour_average (hS : IsDefiningSU S) (hx : Xᴴ = -X) (ht : trace X = 0)
    (Y : Matrix (Fin d) (Fin d) ℂ) :
    averageTrace S (X*Y) =
      (∑ i, colour (probe S i) X * colour (probe S i) Y) / n := by
  change -(trace (X*Y)).re / _ = _
  rw [colour_total hS hx ht]
  have hp : 2*S.V.cT ≠ 0 := mul_ne_zero (by norm_num) S.cV_pos.ne'
  exact mul_div_mul_left _ _ hp

theorem colour_dominates (hS : IsDefiningSU S) (hx : Xᴴ = -X) (ht : trace X = 0) :
    ‖X‖^2 ≤ 2*S.V.cT * ∑ i, (colour (probe S i) X)^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (operator_le_hn _) 2).trans_eq ?_
  rw [hn_sq,hx,Matrix.neg_mul,trace_neg,Complex.neg_re,colour_total hS hx ht]
  simp only [sq]

end Kpz.Profile.Gauge
