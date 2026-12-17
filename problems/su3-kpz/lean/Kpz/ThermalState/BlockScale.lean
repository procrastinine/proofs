import Kpz.ThermalState.BlockPressure

/-!
# Exponential normalization of partition functions

When successive logarithmic increments have an exponentially small
tail, subtracting their limit leaves a summable series. Exponentiating
the remaining constant and its tail gives the scale and a quantitative
asymptotic formula for the partition function.
-/

noncomputable section
open Finset Filter Topology
namespace Kpz.ThermalState.Block

variable {C ρ : ℝ} {f : ℕ → ℝ}

/-- A finite-size sequence with an exponentially accurate leading term. -/
structure Scale (f : ℕ → ℝ) where
  Λ : ℝ
  c : ℝ
  K : ℝ
  ρ : ℝ
  growth : 0 < Λ
  limit_pos : 0 < c
  bound_pos : 0 ≤ K
  rate : 0 < ρ
  small : ρ < 1
  error : ∀ n, |f n / Λ^n - c| ≤ K * ρ^n

theorem increment_limit (hr : 0 < ρ) (hr' : ρ < 1)
    (hf : ∀ m n, m ≤ n → |f m - f n| ≤ C * ρ^m) :
    ∃ a : ℝ, ∀ n, |f n - a| ≤ C * ρ^n := by
  have h : CauchySeq f := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').const_mul C
    rw [mul_zero] at ht
    obtain ⟨m, hm⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    exact ⟨m, fun n hn => by rw [dist_comm, Real.dist_eq]; exact (hf m n hn).trans_lt hm⟩
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete h
  refine ⟨a, fun n => le_of_tendsto ((tendsto_const_nhds.sub ha).abs) ?_⟩
  filter_upwards [eventually_ge_atTop n] with m hm
  exact hf n m hm

theorem increment_tail (hr : 0 < ρ) (hr' : ρ < 1)
    (hf : ∀ n, |f n| ≤ C * ρ^n) (n : ℕ) :
    |(∑ i ∈ range n, f i) - ∑' i, f i| ≤ C * (1-ρ)⁻¹ * ρ^n := by
  have hs := summable_geometric_of_lt_one hr.le hr'
  have hb : Summable f := (hs.mul_left C).of_norm_bounded fun i => by
    rw [Real.norm_eq_abs]; exact hf i
  have hx : Summable (fun i => ‖f (i+n)‖) := (summable_nat_add_iff n).mpr hb.norm
  rw [← hb.sum_add_tsum_nat_add n, sub_add_cancel_left, abs_neg, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hx).trans ?_
  have hle : ∀ i, ‖f (i+n)‖ ≤ (C * ρ^n) * ρ^i := by
    intro i
    rw [Real.norm_eq_abs]
    exact (hf _).trans_eq (by rw [pow_add]; ring)
  refine (hx.tsum_le_tsum hle (hs.mul_left _)).trans_eq ?_
  rw [hs.tsum_mul_left, tsum_geometric_of_lt_one hr.le hr']
  ring

private theorem exp_difference {x y b : ℝ} (hx : x ≤ b) :
    Real.exp x - Real.exp y ≤ Real.exp b * |x-y| := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, add_sub_cancel] at h
  exact (show Real.exp x - Real.exp y ≤ Real.exp x * (x-y) by linarith).trans
    ((mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx) (abs_nonneg _)))

theorem scale_of_increments (hf : ∀ k, 0 < f k) (hf₀ : f 0 = 1)
    (hC : 0 ≤ C) (hr : 0 < ρ) (hr' : ρ < 1)
    (hh : ∀ m n, m ≤ n →
      |(Real.log (f (m+1)) - Real.log (f m)) - (Real.log (f (n+1)) - Real.log (f n))| ≤
        C * ρ^m) : Nonempty (Scale f) := by
  obtain ⟨a,ha⟩ := increment_limit (f := fun n => Real.log (f (n+1)) - Real.log (f n))
    hr hr' hh
  let g := fun n => (Real.log (f (n+1)) - Real.log (f n)) - a
  let s := ∑' i, g i
  let K := C * (1-ρ)⁻¹
  have hk : 0 ≤ K := mul_nonneg hC (inv_nonneg.mpr (sub_nonneg.mpr hr'.le))
  refine ⟨⟨Real.exp a, Real.exp s, Real.exp (s+K) * K, ρ, Real.exp_pos _, Real.exp_pos _,
    mul_nonneg (Real.exp_pos _).le hk, hr, hr', fun n => ?_⟩⟩
  have h := increment_tail (f := g) hr hr' ha n
  have he : (∑ i ∈ range n, g i) = Real.log (f n) - n*a := by
    simp only [g, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    rw [← sum_sub_distrib, sum_range_sub (fun i => Real.log (f i)), hf₀, Real.log_one, sub_zero]
  rw [he] at h
  let x := Real.log (f n) - n*a
  have h₁ : x ≤ s+K := by
    have hle : |x-s| ≤ K := h.trans (mul_le_of_le_one_right hk
      (pow_le_one₀ hr.le hr'.le))
    linarith [le_abs_self (x-s)]
  have h₂ : s ≤ s+K := le_add_of_nonneg_right hk
  have h₃ : |Real.exp x - Real.exp s| ≤ Real.exp (s+K) * |x-s| := by
    exact abs_sub_le_iff.mpr ⟨exp_difference h₁, by rw [abs_sub_comm x]; exact exp_difference h₂⟩
  have he' : Real.exp x = f n / Real.exp a ^ n := by
    rw [show x = Real.log (f n) - n*a from rfl, Real.exp_sub, Real.exp_nat_mul, Real.exp_log (hf n)]
  rw [← he', mul_assoc]
  exact h₃.trans (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)

/-- The free partition function of every nearest-neighbour chain has
a positive leading coefficient and an exponentially small relative error. -/
theorem scale_exists {d : ℕ} [NeZero d] (η : Kpz.Setting.Bond d) (β : ℝ) :
    Nonempty (Scale (Z η β)) := by
  obtain ⟨B⟩ := buffer_exists (one_le_correctionBound η β)
  have hq := B.qpos
  have hm := one_pos.trans_le B.one_le
  have hc := B.change_pos
  exact scale_of_increments (Z_pos η β) (Z_zero _ _)
    (C := B.q * (correctionBound η β * ((2+B.change)*correctionBound η β)))
    (by positivity) B.rho_pos B.rho_lt (fun _ _ h => increment_close η β B h)

end Kpz.ThermalState.Block
