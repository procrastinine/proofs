import Kpz.Transport.CutIdentity
/-! Covariance of the charge transferred through two different bonds. -/
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
namespace Kpz.Transport

open Kpz.CurrentBound Kpz.Fibre Kpz.Rows Kpz.Setting
open Kpz.Lax
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

def cutCov (q : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) (m : ℤ) : ℝ :=
  (⟪Nt q t, Sh m (Nt q t)⟫_ℂ).re / chi q

lemma cutCov_even (t : ℝ) (m : ℤ) : cutCov q t (-m) = cutCov q t m := by
  unfold cutCov
  rw [inner_Sh, neg_neg, ← inner_conj_symm, Complex.conj_re]

private lemma cut_diff (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (t : ℝ) (L : ℕ) :
    2 * chi q * ((∑' x : ℤ, |(x : ℝ)| * ct q t x) - cutCov q t L) =
      ‖Nt q t - Sh (L : ℤ) (Nt q t)‖^2 := by
  rw [← norm_sub_rev, norm_sub_sq_of_norm_eq ((Sh (L : ℤ)).norm_map (Nt q t)), norm_Nt_sq hH h0 ht]
  unfold cutCov
  field_simp [(chi_pos hH h0).ne']

private lemma weighted_summable (ht : trace q = 0) (t : ℝ) (f : ℤ → ℝ)
    (hf : ∀ x, |f x| ≤ |(x : ℝ)|) : Summable fun x => f x * ct q t x := by
  apply Summable.of_norm_bounded ((swapBond d).ct_summable ht t)
  intro x
  rw [Real.norm_eq_abs, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact (hf x).trans (by nlinarith [sq_abs (x : ℝ), sq_nonneg (|(x : ℝ)| - 1)])

private theorem cut_formula_nat (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (t : ℝ) (L : ℕ) :
    cutCov q t L = ∑' x : ℤ, max (|(x : ℝ)| - L) 0 * ct q t x := by
  have he := cut_diff hH h0 ht t L
  have hd := norm_sum_dq_sq hH h0 ht t L
  rw [sum_U_qv, ShL_apply] at hd
  have he' := mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (chi_pos hH h0).ne') (he.trans hd)
  have h₁ := weighted_summable ht t (fun x => |(x : ℝ)|) (by intro x; simp)
  have h₂ := weighted_summable ht t (fun x => min |(x : ℝ)| L) (by
    intro x; rw [abs_of_nonneg (le_min (abs_nonneg _) (Nat.cast_nonneg _))]; exact min_le_left _ _)
  have hcov : cutCov q t L = (∑' x : ℤ, |(x : ℝ)| * ct q t x) - ∑' x : ℤ, min |(x : ℝ)| (L : ℝ) * ct q t x := by linarith
  rw [hcov, ← h₁.tsum_sub h₂]
  apply tsum_congr
  intro x
  by_cases hx : |(x : ℝ)| ≤ L
  · rw [min_eq_left hx, max_eq_right (sub_nonpos.mpr hx)]; ring
  · rw [min_eq_right (le_of_not_ge hx), max_eq_left (sub_nonneg.mpr (le_of_not_ge hx))]; ring

theorem cut_covariance_formula (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (t : ℝ) (m : ℤ) :
    cutCov q t m = ∑' x : ℤ, max (|(x : ℝ)| - |(m : ℝ)|) 0 * ct q t x := by
  cases m with
  | ofNat n => simpa using cut_formula_nat hH h0 ht t n
  | negSucc n =>
    rw [show Int.negSucc n = -((n+1 : ℕ) : ℤ) by rfl, cutCov_even, Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    simpa using cut_formula_nat hH h0 ht t (n+1)

private lemma block_norm (hH : qᴴ = q) (ht : trace q = 0) (L : ℕ) :
    ‖∑ i ∈ range L, qv q ((i : ℤ)+1)‖^2 = L * chi q := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
  simp_rw [inner_sum, inner_qv_qv hH ht]
  simp
  calc _ = ∑ _i ∈ range L, chi q := Finset.sum_congr rfl fun i hi => by rw [if_pos (mem_range.mp hi)]; rfl
       _ = _ := by simp

private theorem cut_bounds_nat (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (t : ℝ) (L : ℕ) :
    let X := ∑' x : ℤ, |(x : ℝ)| * ct q t x
    X - 2 * L ≤ cutCov q t L ∧ cutCov q t L ≤ X := by
  dsimp only
  have he := cut_diff hH h0 ht t L
  let Q := ∑ i ∈ range L, qv q ((i : ℤ)+1)
  have hd : Nt q t - Sh (L : ℤ) (Nt q t) = U t Q - Q := by
    rw [← ShL_apply, ← sum_U_qv, Finset.sum_sub_distrib, ← map_sum]
  rw [hd] at he
  have hn : ‖U t Q - Q‖ ≤ ‖Q‖ + ‖Q‖ := (norm_sub_le _ _).trans_eq (by rw [(swapBond d).norm_U])
  have hb := block_norm hH ht L
  change ‖Q‖ ^ 2 = _ at hb
  have hχ := chi_pos hH h0
  constructor
  · apply (mul_le_mul_iff_right₀ hχ).mp
    nlinarith [sq_le_sq' (by linarith [norm_nonneg (U t Q - Q), norm_nonneg Q] : -(‖Q‖ + ‖Q‖) ≤ ‖U t Q - Q‖) hn]
  · apply (mul_le_mul_iff_right₀ hχ).mp
    nlinarith [sq_nonneg ‖U t Q-Q‖]

theorem cut_covariance_bounds (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (t : ℝ) (m : ℤ) :
    let X := ∑' x : ℤ, |(x : ℝ)| * ct q t x
    X - 2 * |(m : ℝ)| ≤ cutCov q t m ∧ cutCov q t m ≤ X := by
  cases m with
  | ofNat n => simpa using cut_bounds_nat hH h0 ht t n
  | negSucc n =>
    rw [show Int.negSucc n = -((n+1 : ℕ) : ℤ) by rfl, cutCov_even, Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    simpa using cut_bounds_nat hH h0 ht t (n+1)

end Kpz.Transport
