import Kpz.Profile.Wave

/-!
# Comparison on consecutive scales

A power bound between any two real scales a factor of two apart gives the same
power of convergence. The estimate is uniform in auxiliary parameters after
dividing out any prescribed nonnegative weight.
-/
noncomputable section
open Real Filter Set
open scoped Topology
namespace Kpz.Profile

private lemma dyadic_cost {c : ℝ} (hc : 0 < c) : 0 < 1 - (2:ℝ)^(-c) :=
  sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))

private lemma dyadic_total {f : ℝ → ℝ} {c B N₀ : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (h₀ : 0 < N₀) (h : ∀ N ≥ N₀, ∀ M : ℝ, N ≤ M → M ≤ 2*N → |f N - f M| ≤ B * N^(-c))
    {N M : ℝ} (hN : N₀ ≤ N) (hM : N ≤ M) :
    |f N - f M| ≤ B / (1 - (2:ℝ)^(-c)) * N^(-c) := by
  have hd := dyadic_cost hc
  have hN' := h₀.trans_le hN
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (M/N) (by norm_num : (1:ℝ) < 2)
  have hMN := ((div_lt_iff₀ hN').mp hk).le
  clear hk hN'
  induction k generalizing N with
  | zero =>
    rw [pow_zero, one_mul] at hMN
    rw [le_antisymm hM hMN, sub_self, abs_zero]
    have hMp := h₀.trans_le (hN.trans hM)
    positivity
  | succ k ih =>
    have hN' := h₀.trans_le hN
    by_cases hM' : M ≤ 2*N
    · apply (h N hN M hM hM').trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [le_div_iff₀ hd, mul_sub, mul_one]
      exact sub_le_self _ (by positivity)
    have h2 : N ≤ 2*N := by linarith
    have hh := ih (hN.trans h2) (not_le.mp hM').le (by rwa [pow_succ, mul_assoc] at hMN)
    apply (abs_sub_le _ (f (2*N)) _).trans
    apply (add_le_add (h N hN (2*N) h2 le_rfl) hh).trans
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hN'.le]
    apply le_of_eq
    field_simp
    ring

/-- Comparison on a factor-of-two interval suffices, with the geometric-series
constant independent of the starting scale. -/
theorem dyadic_limit {f : ℝ → ℝ} {c B N₀ : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (h₀ : 0 < N₀) (h : ∀ N ≥ N₀, ∀ M : ℝ, N ≤ M → M ≤ 2*N → |f N - f M| ≤ B * N^(-c)) :
    ∃ a : ℝ, Tendsto f atTop (𝓝 a) ∧
      ∀ N ≥ N₀, |f N - a| ≤ B / (1 - (2:ℝ)^(-c)) * N^(-c) := by
  have hbound := @dyadic_total f c B N₀ hc hB h₀ h
  have he : Tendsto (fun N : ℝ => B / (1 - (2:ℝ)^(-c)) * N^(-c)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hc).const_mul (B / (1 - (2:ℝ)^(-c)))
  have hC : CauchySeq f := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N₁, h₁⟩ := eventually_atTop.mp (he.eventually (gt_mem_nhds hε))
    refine ⟨max N₀ N₁, ?_⟩
    intro u hu v hv
    rw [Real.dist_eq]
    rcases le_total u v with huv | hvu
    · exact (hbound (le_trans (le_max_left _ _) hu) huv).trans_lt
        (h₁ u (le_trans (le_max_right _ _) hu))
    · rw [abs_sub_comm]
      exact (hbound (le_trans (le_max_left _ _) hv) hvu).trans_lt
        (h₁ v (le_trans (le_max_right _ _) hv))
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨a, ha, fun N hN => le_of_tendsto ((tendsto_const_nhds.sub ha).abs) ?_⟩
  filter_upwards [eventually_ge_atTop N] with M hM
  exact hbound hN hM

/-- The same comparison works for a family with an unbounded parameter set. -/
theorem weighted_dyadic_limit {ι : Type*} {F : ℝ → ι → ℝ} {W : ι → ℝ}
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hW : ∀ p, 0 ≤ W p)
    (h : ∀ᶠ N : ℝ in atTop, ∀ M : ℝ, N ≤ M → M ≤ 2*N → ∀ p,
      |F N p - F M p| ≤ C * W p * N^(-c)) :
    ∃ (G : ι → ℝ) (A : ℝ), 0 < A ∧
      ∀ᶠ N : ℝ in atTop, ∀ p, |F N p - G p| ≤ A * W p * N^(-c) := by
  obtain ⟨N₀, h₀⟩ := eventually_atTop.mp (h.and (eventually_gt_atTop (0:ℝ)))
  have hd := dyadic_cost hc
  choose G hG using fun p => dyadic_limit (f := fun N => F N p) hc (mul_nonneg hC.le (hW p))
    (h₀ N₀ le_rfl).2 (fun N hN M hM hM' => (h₀ N hN).1 M hM hM' p)
  refine ⟨G, C / (1 - (2:ℝ)^(-c)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N₀] with N hN p
  exact ((hG p).2 N hN).trans_eq (by ring)

end Kpz.Profile
