import Kpz.Headline.Trace
import Kpz.Headline.TraceBoundary

/-!
# A finite observation window for the permutation chain

At time t it is enough to keep 128t sites on either side of the initial
charge. Inside the window the open evolution approximates the infinite
one. Outside it the correlation itself is small. The resulting error
is summable in space, including a linear weight for first moments.
-/

noncomputable section

open Filter Real Matrix
open scoped Topology InnerProductSpace

namespace Kpz.Headline

open Kpz.Setting Kpz.Rows Kpz.CurrentBound Kpz.Experiment

variable {d n : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {x : ℤ} {t : ℝ}

private lemma correlation_open (hh : qᴴ = q) (hx : -(n:ℤ) ≤ x ∧ x ≤ n) (t : ℝ) :
    correlation q n t x =
      ⟪qv q x, UΛ (-(n:ℤ)) (2*n+1) t (qv q 0)⟫_ℂ / (chi q : ℂ) := by
  have hx' : -(n:ℤ) ≤ x ∧ x < -(n:ℤ) + ((2*n+1 : ℕ) : ℤ) := by omega
  have h₀ : -(n:ℤ) ≤ 0 ∧ 0 < -(n:ℤ) + ((2*n+1 : ℕ) : ℤ) := by omega
  rw [correlation_eq, ← emb_siteCharge q _ _ _ hx', ← emb_siteCharge q _ _ _ h₀,
    ← spinPair_heisenberg, spinPair, heisenberg, siteCharge_hermitian hh]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring1

/-- In the bulk the time integral of the boundary error controls every site. -/
theorem correlation_error (hh : qᴴ = q) (hq : q ≠ 0)
    (hn : 1 ≤ n) (hx : -(n:ℤ) ≤ x ∧ x ≤ n) (ht : 0 ≤ t) :
    ‖correlation q n t x - (ct q t x : ℂ)‖ ≤ 16 * (n+1 : ℝ) * exp (32*t - n) * t := by
  have hχ := chi_pos hh hq
  have hx' : ‖qv q x‖ = ‖qv q 0‖ := by
    have h := (Sh x).norm_map (qv q 0)
    rwa [Sh_qv, zero_add] at h
  have h₀ : ‖qv q 0‖ ^ 2 = chi q := by
    have h := inner_qv_qv_self hh 0
    rw [inner_self_eq_norm_sq_to_K] at h
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow]
    exact h
  have h := (swapBond d).open_pair_error (qv_mem (q := q) 0)
    (mem_Loc_of_mem (qv_mem (q := q) x)) hn ht
  rw [hx', swapBond_M, mul_one, mul_one] at h
  rw [correlation_open hh hx, (swapBond d).ct_eq hh, ← sub_div,
    norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hχ, div_le_iff₀ hχ]
  exact h.trans (by rw [← h₀]; exact le_of_eq (by ring1))

omit [NeZero d] in
private lemma arithmetic_error (hn : 128*t ≤ n) (ht : 0 ≤ t) (hx : |(x:ℝ)| ≤ n) :
    16 * (n+1 : ℝ) * exp (32*t - n) * t ≤
      1024 * exp (-(n:ℝ)/4) * exp (-(1/4 * |(x:ℝ)|)) := by
  have he : (n+1 : ℝ) ≤ 8 * exp (n/8) := by linarith [add_one_le_exp ((n:ℝ)/8)]
  have he' : t ≤ 8 * exp (n/8) := by linarith
  calc
    _ ≤ 16 * (8 * exp (n/8)) * exp (32*t - n) * (8 * exp (n/8)) := by gcongr
    _ = 1024 * exp (n/8 + (32*t - n) + n/8) := by simp only [exp_add]; ring1
    _ ≤ _ := by
      rw [mul_assoc, ← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)

/-- A separable bound with exponential decay in the radius and the distance.
The constant is independent of both the observation time and the finite volume. -/
theorem correlation_error_exp (hh : qᴴ = q) (hq : q ≠ 0) (htr : trace q = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (t : ℝ), 1 ≤ n → 0 ≤ t → 128*t ≤ n → ∀ x : ℤ,
      ‖correlation q n t x - (ct q t x : ℂ)‖ ≤
        C * exp (-(n:ℝ)/4) * exp (-(1/4 * |(x:ℝ)|)) := by
  obtain ⟨C, hC, hdec⟩ := Bond.ct_decay (η := swapBond d) htr
  refine ⟨1024+C, by positivity, fun n t hn ht htn x => ?_⟩
  by_cases hx : -(n:ℤ) ≤ x ∧ x ≤ n
  · have hx' : |(x:ℝ)| ≤ n := by rw [abs_le]; exact_mod_cast hx
    exact (correlation_error hh hq hn hx ht).trans ((arithmetic_error htn ht hx').trans
      (by gcongr; linarith))
  have hx' : (n:ℝ) ≤ |(x:ℝ)| := by
    by_contra! he
    rw [abs_lt] at he
    exact hx (by exact_mod_cast And.intro he.1.le he.2.le)
  have hz : correlation q n t x = 0 := by
    rw [correlation, chargeAt, dite_eq_right hx, Matrix.zero_mul, trace_zero, zero_div]
  rw [hz, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  have h := hdec t x
  rw [swapBond_M, mul_one, abs_of_nonneg ht, mul_assoc, ← exp_add] at h
  rw [mul_assoc, ← exp_add]
  exact h.trans (mul_le_mul (by linarith) (exp_le_exp.mpr (by linarith)) (by positivity) (by positivity))

omit [NeZero d] in
lemma correlation_outside (q : Matrix (Fin d) (Fin d) ℂ) (t : ℝ)
    (hx : x ∉ Finset.Icc (-(n:ℤ)) n) : correlation q n t x = 0 := by
  rw [Finset.mem_Icc] at hx
  rw [correlation, chargeAt, dite_eq_right hx, Matrix.zero_mul, trace_zero, zero_div]

/-- A finite weighted sum of literal matrix traces at fixed time. -/
def finiteTest (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (t : ℝ) (g : ℤ → ℂ) : ℂ :=
  ∑ x ∈ Finset.Icc (-(n:ℤ)) n, g x * correlation q n t x

/-- The error bound applies uniformly to tests growing at most linearly.
The test may depend on the volume, time and a trial scaling parameter. -/
theorem finiteTest_error (hh : qᴴ = q) (hq : q ≠ 0) (htr : trace q = 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (t : ℝ), 1 ≤ n → 0 ≤ t → 128*t ≤ n →
      ∀ g : ℤ → ℂ, (∀ x, ‖g x‖ ≤ 1+|(x:ℝ)|) →
      ‖finiteTest q n t g - ∑' x : ℤ, g x * (ct q t x : ℂ)‖ ≤ A * exp (-(n:ℝ)/4) := by
  obtain ⟨C, hC, h⟩ := correlation_error_exp hh hq htr
  let f (x : ℤ) := (1+|(x:ℝ)|) * exp (-(1/4 * |(x:ℝ)|))
  have hpos (x : ℤ) : 0 ≤ f x := by unfold f; positivity
  have hf : Summable f := by
    refine Summable.of_nonneg_of_le hpos (fun x => ?_)
      ((summable_exp_neg_mul_abs (by norm_num : (0:ℝ)<1/8)).mul_left 8)
    calc f x ≤ (8 * exp (1/8 * |(x:ℝ)|)) * exp (-(1/4 * |(x:ℝ)|)) := by
            apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
            linarith [add_one_le_exp (1/8 * |(x:ℝ)|)]
      _ = _ := by rw [mul_assoc, ← exp_add]; congr 2; ring
  refine ⟨C * ∑' x, f x, mul_nonneg hC.le (tsum_nonneg hpos),
    fun n t hn ht htn g hg => ?_⟩
  have hout (x : ℤ) (hx : x ∉ Finset.Icc (-(n:ℤ)) n) : g x * correlation q n t x = 0 := by
    rw [correlation_outside q t hx, mul_zero]
  have hfinite : Summable (fun x => g x * correlation q n t x) := summable_of_ne_finset_zero hout
  have hmajor (x : ℤ) :
      ‖g x * correlation q n t x - g x * (ct q t x : ℂ)‖ ≤ C * exp (-(n:ℝ)/4) * f x := by
    rw [← mul_sub, norm_mul]
    refine (mul_le_mul (hg x) (h n t hn ht htn x) (norm_nonneg _) (by positivity)).trans_eq ?_
    unfold f
    ring
  have hsum := hf.mul_left (C * exp (-(n:ℝ)/4))
  have hdiff := Summable.of_norm_bounded hsum hmajor
  have hinf : Summable fun x : ℤ => g x * (ct q t x : ℂ) := by
    simpa only [sub_sub_cancel] using hfinite.sub hdiff
  have htest : ∑' x, g x * correlation q n t x = finiteTest q n t g := tsum_eq_sum hout
  rw [← htest, ← hfinite.tsum_sub hinf]
  refine (norm_tsum_le_tsum_norm hdiff.norm).trans ((hdiff.norm.tsum_le_tsum hmajor hsum).trans ?_)
  rw [tsum_mul_left]
  exact le_of_eq (by ring1)

end Kpz.Headline

