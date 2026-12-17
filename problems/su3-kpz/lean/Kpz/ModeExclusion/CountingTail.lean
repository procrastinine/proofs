import Kpz.Experiment.CountingMomentsLimit
import Kpz.ModeExclusion.Moments

/-!
# Polynomial tests of weak convergence for ordered observation limits

A bound on the sixth moment controls the second and fourth moments.
The filter for the observations may first enlarge a finite volume and
then dilate a block, with no common rate for the two limits.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

namespace Kpz.ModeExclusion.Counting

variable {ι : Type*} {l : Filter ι} [l.NeBot] {P : ι → ProbabilityMeasure ℝ}
  {Q : ProbabilityMeasure ℝ} {r k : ℕ} {C R : ℝ}

def Budget (r : ℕ) (C : ℝ) (Q : ProbabilityMeasure ℝ) : Prop :=
  Integrable (fun x => x^r) (Q : Measure ℝ) ∧ (∫ x, x^r ∂(Q : Measure ℝ)) ≤ C

lemma closed_budget (hr : Even r) (C : ℝ) : IsClosed {Q | Budget r C Q} := by
  apply IsSeqClosed.isClosed
  intro u Q hu hQ
  exact Experiment.weak_limit_moment_bound hQ (continuous_id.pow r) (fun x => hr.pow_nonneg x)
    (fun n => (hu n).1) (fun n => (hu n).2)

def clipped (k : ℕ) (R : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min (|x|^k) (|R|^k))
    (by fun_prop) (|R|^k) (fun x => by
      rw [Real.norm_of_nonneg (show 0 ≤ min (|x|^k) (|R|^k) by positivity)]
      exact min_le_right _ _)

lemma clipped_tail (hr : Even r) (hk : Even k) (hkr : k < r) (hR : 1 ≤ R) (x : ℝ) :
    |x^k - clipped k R x| ≤ x^r/R := by
  have hR' := zero_lt_one.trans_le hR
  change |x^k - min (|x|^k) (|R|^k)| ≤ _
  rw [← hk.pow_abs x,← hr.pow_abs x,abs_of_nonneg hR'.le]
  rcases le_total |x| R with h|h
  · rw [min_eq_left (pow_le_pow_left₀ (abs_nonneg _) h _),sub_self,abs_zero]
    positivity
  rw [min_eq_right (pow_le_pow_left₀ hR'.le h _),
    abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hR'.le h _)),le_div_iff₀ hR']
  calc
    _ ≤ |x|^k * R := mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hR'.le
    _ ≤ |x|^k * |x| := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ _ := by rw [← pow_succ]; exact pow_le_pow_right₀ (hR.trans h) hkr

lemma Budget.error (hr : Even r) (hk : Even k) (hkr : k < r) (hR : 1 ≤ R)
    (h : Budget r C Q) :
    |(∫ x, x^k ∂(Q : Measure ℝ)) - ∫ x, clipped k R x ∂(Q : Measure ℝ)| ≤ C/R := by
  have hR' := zero_lt_one.trans_le hR
  have hg := (clipped k R).integrable (Q : Measure ℝ)
  have hi := h.1.div_const R
  have hj : Integrable (fun x => x^k - clipped k R x) (Q : Measure ℝ) :=
    hi.mono' (by fun_prop) (.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact clipped_tail hr hk hkr hR x)
  have hf : Integrable (fun x => x^k) (Q : Measure ℝ) := by
    simpa only [Pi.add_def,sub_add_cancel] using hj.add hg
  rw [← integral_sub hf hg]
  refine abs_integral_le_integral_abs.trans ((integral_mono hj.abs hi
    (clipped_tail hr hk hkr hR)).trans ?_)
  rw [integral_div]
  exact div_le_div_of_nonneg_right h.2 hR'.le

end Kpz.ModeExclusion.Counting
