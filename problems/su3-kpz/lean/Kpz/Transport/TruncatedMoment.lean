import Kpz.Transport.CutSum
import Kpz.Transport.Exponents

/-! Finite sums over transferred-current covariances and the truncated second moment. -/
noncomputable section
open Real Filter Matrix Finset
open scoped Topology
namespace Kpz.Transport

open Kpz.Setting
open Kpz.Lax
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

def truncatedMoment (q : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) (M : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc (-(M:ℤ)) M, cutCov q t m

private lemma sum_successors (M : ℕ) : (∑ i ∈ range M, ((i:ℝ)+1)) = M*(M+1)/2 := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_range_succ, ih]; push_cast; ring

theorem truncated_bounds (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (t : ℝ) (M : ℕ) :
    let X := ∑' x : ℤ, |(x:ℝ)| * ct q t x
    (2*M+1)*X - 2*M*(M+1) ≤ truncatedMoment q t M ∧ truncatedMoment q t M ≤ (2*M+1)*X := by
  dsimp only
  let X := ∑' x : ℤ, |(x:ℝ)| * ct q t x
  have h (i : ℕ) : X-2*((i:ℝ)+1) ≤ cutCov q t ((i:ℤ)+1) ∧ cutCov q t ((i:ℤ)+1) ≤ X := by
    simpa [X, abs_of_nonneg (by positivity : (0:ℝ) ≤ i+1)] using cut_covariance_bounds hH h0 ht t ((i:ℤ)+1)
  have a := sum_le_sum (s := range M) (fun i _ => (h i).1)
  have b := sum_le_sum (s := range M) (fun i _ => (h i).2)
  rw [sum_sub_distrib, ← mul_sum, sum_successors] at a
  simp only [sum_const, card_range, nsmul_eq_mul] at a b
  have hz : cutCov q t 0 = X := by
    simp [cut_covariance_formula hH h0 ht, X]
  unfold truncatedMoment
  rw [sum_Icc_even _ (cutCov_even t) M, hz]
  change (2*M+1)*X - 2*M*(M+1) ≤ _ ∧ _ ≤ (2*M+1)*X
  constructor <;> linarith

theorem truncated_at_half (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (t : ℝ) :
    let X := ∑' x : ℤ, |(x:ℝ)| * ct q t x
    let M := ⌊X/2⌋₊
    X^2/4 ≤ truncatedMoment q t M ∧ truncatedMoment q t M ≤ X^2 + X := by
  let X := ∑' x : ℤ, |(x:ℝ)| * ct q t x
  let M := ⌊X/2⌋₊
  change X^2/4 ≤ truncatedMoment q t M ∧ truncatedMoment q t M ≤ X^2 + X
  have hx : 0 ≤ X := by unfold X; rw [← Kpz.Main.cut_identity q hH h0 ht t]; positivity
  have hl : (M:ℝ) ≤ X/2 := Nat.floor_le (by positivity)
  have hu : X/2 < (M:ℝ)+1 := Nat.lt_floor_add_one _
  have hb := truncated_bounds hH h0 ht t M
  change (2*M+1)*X - 2*M*(M+1) ≤ _ ∧ _ ≤ (2*M+1)*X at hb
  refine ⟨le_trans ?_ hb.1, hb.2.trans ?_⟩
  · have a : 0 ≤ X-2*M := by linarith
    have b : 0 ≤ 4-(X-2*M) := by linarith
    nlinarith [mul_nonneg a b, mul_nonneg (Nat.cast_nonneg M : (0:ℝ) ≤ M) a, sq_nonneg (M:ℝ)]
  · nlinarith [mul_nonneg hx (show 0 ≤ X-2*M by linarith)]

theorem truncated_weight_formula (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (t : ℝ) (M : ℕ) :
    truncatedMoment q t M = ∑' x : ℤ, (∑ m ∈ Finset.Icc (-(M:ℤ)) M, cutWeight x m) * ct q t x := by
  unfold truncatedMoment
  simp_rw [Finset.sum_mul]
  rw [Summable.tsum_finsetSum]
  · exact sum_congr rfl fun m _ => cut_covariance_formula hH h0 ht t m
  · intro m _
    apply Summable.of_norm_bounded ((swapBond d).ct_summable ht t)
    intro x
    have hnn : 0 ≤ cutWeight x m := le_max_right _ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (max_le (sub_le_self _ (abs_nonneg _)) (abs_nonneg _)).trans (by nlinarith [sq_abs (x:ℝ), sq_nonneg (|(x:ℝ)|-1)])

end Kpz.Transport
