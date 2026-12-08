import Kpz.Transport.TwoCuts
/-! The sum of all two-bond transfer covariances is the second spatial moment. -/
noncomputable section
set_option maxHeartbeats 1200000
open Matrix Finset
namespace Kpz.Transport

open Kpz.Setting
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

def cutWeight (x m : ℤ) : ℝ := max (|(x : ℝ)| - |(m : ℝ)|) 0

private lemma weight_outside (x m : ℤ) (hm : m ∉ Finset.Icc (-((x.natAbs : ℕ) : ℤ)) x.natAbs) :
    cutWeight x m = 0 := by
  apply max_eq_right
  have h : |x| ≤ |m| := by
    simp only [Finset.mem_Icc, Int.natCast_natAbs] at hm
    rw [le_abs]; omega
  exact sub_nonpos.mpr (by exact_mod_cast h)

private lemma sum_nat (n : ℕ) : (∑ i ∈ range n, (i : ℝ)) = n * (n-1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

theorem tsum_cutWeight (x : ℤ) : ∑' m, cutWeight x m = (x : ℝ)^2 := by
  let n := x.natAbs
  have hx : |(x : ℝ)| = n := by rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [tsum_eq_sum (s := Finset.Icc (-(n : ℤ)) n) (weight_outside x), sum_Icc_even _ (fun m => by simp [cutWeight]) n]
  have hw (i : ℕ) (hi : i ∈ range n) : cutWeight x ((i : ℤ)+1) = (n : ℝ) - ((i : ℝ)+1) := by
    have H : i+1 ≤ n := mem_range.mp hi
    have H' : (i:ℝ)+1 ≤ n := by exact_mod_cast H
    simp [cutWeight, hx, abs_of_nonneg (by positivity : (0:ℝ) ≤ i+1), max_eq_left (sub_nonneg.mpr H')]
  rw [Finset.sum_congr rfl hw, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_nat]
  have h0 : cutWeight x 0 = n := by simp [cutWeight,hx]
  rw [h0, ← sq_abs (x:ℝ), hx]
  simp; ring

theorem sum_cut_covariances (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (t : ℝ) :
    HasSum (cutCov q t) (∑' x : ℤ, (x : ℝ)^2 * ct q t x) := by
  let f (x m : ℤ) := cutWeight x m * ct q t x
  have habs : Summable (fun p : ℤ × ℤ => cutWeight p.1 p.2 * |ct q t p.1|) := by
    apply (summable_prod_of_nonneg (f := fun p : ℤ × ℤ => cutWeight p.1 p.2 * |ct q t p.1|) (fun p => mul_nonneg (le_max_right _ _) (abs_nonneg _))).2
    constructor
    · intro x
      apply summable_of_ne_finset_zero (s := Finset.Icc (-(x.natAbs : ℤ)) x.natAbs)
      intro m hm
      simp [weight_outside x m hm]
    · simp_rw [tsum_mul_right, tsum_cutWeight]
      exact Summable.of_nonneg_of_le (fun x => by positivity) (fun x => by
        gcongr; linarith) ((swapBond d).ct_summable ht t)
  have hf : Summable (Function.uncurry f) := Summable.of_norm_bounded habs (fun p => by
    change ‖cutWeight p.1 p.2 * ct q t p.1‖ ≤ cutWeight p.1 p.2 * |ct q t p.1|
    have hnn : 0 ≤ cutWeight p.1 p.2 := le_max_right _ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn])
  have he (m : ℤ) : cutCov q t m = ∑' x, f x m := cut_covariance_formula hH h0 ht t m
  have h' : Summable (fun m => ∑' x, f x m) := hf.prod_symm.prod
  rw [show cutCov q t = _ from funext he]
  have hh : (∑' m, ∑' x, f x m) = ∑' x : ℤ, (x : ℝ)^2 * ct q t x := by
    rw [hf.tsum_comm]
    simp [f, tsum_mul_right, tsum_cutWeight]
  exact hh ▸ h'.hasSum

end Kpz.Transport
