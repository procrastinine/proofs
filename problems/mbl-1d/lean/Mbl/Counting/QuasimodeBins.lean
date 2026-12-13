module

public import Mbl.Counting.Quasimode

/-!
# Grouping the outcomes of a projective measurement

At infinite temperature, replacing individual outcomes by bins sums
the original probabilities over both fibers. Returning to a bin of
diameter at most r then implies a transfer in the interval [−r,r].
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting

open Matrix Finset Mbl.TraceBasis Mbl.Memory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {K I J : Type*} [Fintype K] [DecidableEq K] [Fintype I]
    {P : I → Matrix K K ℂ} {H U : Matrix K K ℂ} {T : ℝ}

omit [Fintype I] in
lemma joint_continuous (P : I → Matrix K K ℂ) (H : Matrix K K ℂ) (i j : I) :
    Continuous (fun t => joint P (tracial K) (propagator H (-t)) i j) := by
  have hd : Continuous (propagator H) := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_exp_smul_const (Complex.I • H) t).continuousAt
  let B (t : ℝ) := P j * propagator H (-t) * P i
  have hb : Continuous B :=
    (continuous_const.mul (hd.comp (continuous_id'.neg))).mul continuous_const
  exact Complex.continuous_re.comp ((Matrix.traceLinearMap K ℝ ℂ).toContinuousLinearMap.continuous.comp
    ((hb.mul continuous_const).mul hb.star))

lemma inRange_continuous (P : I → Matrix K K ℂ) (m : I → ℝ)
    (H : Matrix K K ℂ) (r : ℝ) : Continuous (fun t => inRange P m H t r) := by
  unfold inRange
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  by_cases h : |m j - m i| ≤ r
  · simpa only [ite_eq_left h] using joint_continuous P H i j
  · simp only [ite_eq_right h]
    exact continuous_const

lemma returnProb_continuous (P : I → Matrix K K ℂ) (H : Matrix K K ℂ) :
    Continuous (returnProb P H) :=
  continuous_finsetSum _ fun i _ => joint_continuous P H i i

lemma triangular_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t, f t ≤ g t) (hT : 0 < T) : triangular f T ≤ triangular g T := by
  have hc : Continuous (fun t : ℝ => 2 * (T-t) / T^2) := by fun_prop
  exact intervalIntegral.integral_mono_on hT.le ((hc.mul hf).intervalIntegrable _ _)
    ((hc.mul hg).intervalIntegrable _ _) (fun t ht => mul_le_mul_of_nonneg_left (h t)
      (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ht.2)) (sq_nonneg _)))

omit [Fintype I] in
lemma joint_trace (hp : Projective P) (U : Matrix K K ℂ) (i j : I) :
    joint P (tracial K) U i j =
      (trace (P i * (star U * P j * U))).re / (Fintype.card K : ℝ) := by
  rw [joint, mass_tracial, hsSq, star_mul, star_mul,
    (hp.positive i).isHermitian.isSelfAdjoint.star_eq,
    (hp.positive j).isHermitian.isSelfAdjoint.star_eq]
  have he : P i * (star U * P j) * (P j * U * P i) =
      P i * (star U * P j * U) * P i := by
    simp only [mul_assoc]
    rw [← mul_assoc (P j) (P j), hp.idempotent]
  rw [he, trace_mul_cycle, hp.idempotent]

variable [DecidableEq J]

/-- The projection onto a bin of outcomes. -/
def grouped (P : I → Matrix K K ℂ) (q : I → J) (j : J) :=
  ∑ i ∈ univ.filter (fun i => q i = j), P i

omit [DecidableEq K] in
lemma grouped_prob (P : I → Matrix K K ℂ) (q : I → J) (U : Matrix K K ℂ)
    (i : K) (j : J) :
    sectorProb (grouped P q) U i j =
      ∑ m ∈ univ.filter (fun m => q m = j), sectorProb P U i m := by
  simp only [sectorProb, Mbl.LateTime.expectation, coords, grouped, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.sum_apply, Complex.re_sum]

variable [Fintype J]

theorem grouped_projective (hp : Projective P) (q : I → J) :
    Projective (grouped P q) := by
  classical
  refine ⟨Measurement.of_finite (fun j => Matrix.nonneg_iff_posSemidef.mp
    (sum_nonneg fun i _ => (hp.positive i).nonneg)) ?_, ?_, ?_⟩
  · exact (sum_fiberwise univ q P).trans (sum_projections hp)
  · intro j
    rw [grouped, Matrix.sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [Matrix.mul_sum, sum_eq_single_of_mem i hi, hp.idempotent]
    exact fun l _ hl => hp.orthogonal i l hl.symm
  · intro j k hjk
    rw [grouped, grouped, Matrix.sum_mul]
    refine sum_eq_zero fun i hi => ?_
    rw [Matrix.mul_sum]
    refine sum_eq_zero fun l hl => hp.orthogonal i l ?_
    exact fun he => hjk ((mem_filter.mp hi).2.symm.trans
      ((congrArg q he).trans (mem_filter.mp hl).2))

theorem grouped_joint (hp : Projective P) (q : I → J) (U : Matrix K K ℂ) (a b : J) :
    joint (grouped P q) (tracial K) U a b =
      ∑ i ∈ univ.filter (fun i => q i = a), ∑ j ∈ univ.filter (fun j => q j = b),
        joint P (tracial K) U i j := by
  rw [joint_trace (grouped_projective hp q), grouped, grouped, Matrix.sum_mul]
  simp only [joint_trace hp, Matrix.mul_sum, Matrix.sum_mul, trace_sum, Complex.re_sum,
    Finset.sum_div]

theorem grouped_return (hp : Projective P) (q : I → J) (H : Matrix K K ℂ) (t : ℝ) :
    returnProb (grouped P q) H t = ∑ i, ∑ j,
      if q j = q i then joint P (tracial K) (propagator H (-t)) i j else 0 := by
  rw [returnProb, ← sum_fiberwise univ q (fun i => ∑ j,
    if q j = q i then joint P (tracial K) (propagator H (-t)) i j else 0)]
  refine sum_congr rfl fun a _ => ?_
  rw [grouped_joint hp]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_filter, (mem_filter.mp hi).2]

theorem grouped_inRange (hp : Projective P) (q : I → J) (H : Matrix K K ℂ)
    {m : I → ℝ} {r : ℝ} (hbin : ∀ i j, q i = q j → |m i - m j| ≤ r)
    (hT : 0 < T) :
    triangular (returnProb (grouped P q) H) T ≤ triangular (fun t => inRange P m H t r) T := by
  refine triangular_mono (returnProb_continuous _ _) (inRange_continuous _ _ _ _) ?_ hT
  intro t
  rw [grouped_return hp]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases h : q j = q i
  · rw [ite_eq_left h, ite_eq_left (hbin _ _ h)]
  · rw [ite_eq_right h]
    split_ifs
    · exact joint_nonneg tracial_pos _ _ _
    · exact le_rfl

end Mbl.Counting
