module

public import Mbl.Counting.QuasimodeOffset

/-!
# A charge grid chosen from the measured law

The triangular average defines nonnegative weights on pairs of
outcomes. Place the charge grid so the weight separated by a grid
boundary among pairs within distance R is at most R/r.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting

open Matrix Finset Mbl.TraceBasis Mbl.Memory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {K I : Type*} [Fintype K] [DecidableEq K] [Fintype I]
    {P : I → Matrix K K ℂ} {H : Matrix K K ℂ} {r T R : ℝ}

/-- Grid labels restricted to the finitely many occupied bins. -/
def binLabel (m : I → ℝ) (r u : ℝ) :=
  Set.rangeFactorization (fun i => bin r u (m i))

omit [Fintype I] in
lemma binLabel_eq (m : I → ℝ) (r u : ℝ) (i j : I) :
    binLabel m r u i = binLabel m r u j ↔ bin r u (m i) = bin r u (m j) :=
  Subtype.ext_iff

private def pairWeight (P : I → Matrix K K ℂ) (H : Matrix K K ℂ) (T : ℝ) (a : I × I) :=
  triangular (fun t => joint P (tracial K) (propagator H (-t)) a.1 a.2) T

omit [Fintype I] in
private lemma pair_nonneg (P : I → Matrix K K ℂ) (H : Matrix K K ℂ)
    (hT : 0 < T) (a : I × I) : 0 ≤ pairWeight P H T a :=
  (Block.triangular_constant hT 0).ge.trans (triangular_mono continuous_const
    (joint_continuous _ _ _ _) (fun _ => joint_nonneg tracial_pos _ _ _) hT)

private theorem triangular_sum {A : Type*} [Fintype A] {F : A → ℝ → ℝ}
    (hc : ∀ i, Continuous (F i)) (T : ℝ) :
    (∑ i, triangular (F i) T) = triangular (fun t => ∑ i, F i t) T := by
  have hw (i : A) : Continuous (fun t => 2 * (T-t) / T^2 * F i t) :=
    Continuous.mul (by fun_prop) (hc i)
  unfold triangular
  simp_rw [Finset.mul_sum]
  exact (intervalIntegral.integral_finsetSum (fun i _ => (hw i).intervalIntegrable _ _)).symm

private theorem test_mass (P : I → Matrix K K ℂ) (H : Matrix K K ℂ) (T : ℝ)
    (A : I × I → Prop) [DecidablePred A] :
    (∑ a, if A a then pairWeight P H T a else 0) =
      triangular (fun t => ∑ i, ∑ j, if A (i,j) then
        joint P (tracial K) (propagator H (-t)) i j else 0) T := by
  let F (a : I × I) (t : ℝ) :=
    if A a then joint P (tracial K) (propagator H (-t)) a.1 a.2 else 0
  have hc (a : I × I) : Continuous (F a) := by
    by_cases h : A a
    · simpa only [F,ite_eq_left h] using joint_continuous P H a.1 a.2
    · simp only [F,ite_eq_right h]
      exact continuous_const
  have he (a : I × I) :
      (if A a then pairWeight P H T a else 0) = triangular (F a) T := by
    by_cases h : A a
    · simp only [F,ite_eq_left h,pairWeight]
    · simp [F,h,triangular]
  simp_rw [he]
  rw [triangular_sum hc]
  simp only [Fintype.sum_prod_type, F]

variable [Nonempty K]

private theorem pair_total (hH : H.IsHermitian) (hp : Projective P) (hT : 0 < T) :
    ∑ a, pairWeight P H T a = 1 := by
  have h := test_mass P H T (fun _ => True)
  have ht (t : ℝ) := joint_normalized hp trace_tracial
    (propagator_unitary hH.isSelfAdjoint (-t))
  simpa only [ite_true, ht, Block.triangular_constant hT] using h

/-- For an appropriate offset the binned return probability recovers
the transfer probability up to R/r. -/
theorem charge_offset (hH : H.IsHermitian) (hp : Projective P) (m : I → ℝ)
    (hr : 0 < r) (hR : 0 ≤ R) (hT : 0 < T) :
    ∃ u : ℝ, triangular (fun t => inRange P m H t R) T - R/r ≤
      triangular (returnProb (grouped P (binLabel m r u)) H) T := by
  let A (a : I × I) := |m a.2 - m a.1| ≤ R
  let W (a : I × I) := if A a then pairWeight P H T a else 0
  have hw (a : I × I) : 0 ≤ W a := by
    unfold W
    split_ifs
    · exact pair_nonneg P H hT a
    · exact le_rfl
  have hle (a : I × I) : W a ≤ pairWeight P H T a := by
    unfold W
    split_ifs
    · exact le_rfl
    · exact pair_nonneg P H hT a
  have hs : ∑ a, W a = triangular (fun t => inRange P m H t R) T := test_mass P H T A
  have he : ∑ a, W a * |m a.2 - m a.1| ≤ R := by
    have h : ∑ a, pairWeight P H T a * R = R := by
      rw [← Finset.sum_mul, pair_total hH hp hT, one_mul]
    refine le_trans (sum_le_sum fun a _ => ?_) h.le
    unfold W
    split_ifs with ha
    · exact mul_le_mul_of_nonneg_left ha (pair_nonneg _ _ hT a)
    · rw [zero_mul]
      exact mul_nonneg (pair_nonneg _ _ hT a) hR
  obtain ⟨u,hu⟩ := weighted_offset hr (fun a : I × I => m a.2) (fun a => m a.1) W hw
  refine ⟨u, le_trans (sub_le_sub hs.ge (div_le_div_of_nonneg_right he hr.le)) (hu.trans ?_)⟩
  have hg := test_mass P H T (fun a => bin r u (m a.2) = bin r u (m a.1))
  rw [funext (grouped_return hp (binLabel m r u) H)]
  simp_rw [binLabel_eq]
  refine le_trans (sum_le_sum fun a _ => ?_) hg.le
  split_ifs
  · exact hle a
  · exact le_rfl

end Mbl.Counting
