import Kpz.Profile.LimitDyadic

/-!
# Comparing the physical and classical phase averages

Two scales can be tested against a common classical list size. The logarithm
in the localization error is absorbed before summing the comparisons, so
the real scale and the classical cutoff each have a power rate.
-/
noncomputable section
open Real Filter Set
open scoped Topology
namespace Kpz.Profile

/-- A finite-scale comparison for two families of phase averages. The polynomial
degree of the second error can be arbitrarily large. -/
def PhaseComparison (P Ψ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ (m : ℕ) (δ c C : ℝ), 0 < δ ∧ 0 < c ∧ 0 < C ∧
    ∀ᶠ N : ℝ in atTop, ∀ ε K : ℝ, 0 < ε → ε < 1/4 → 4 * N^(-δ) ≤ ε →
      1 ≤ K → K ≤ N^(1/10:ℝ) → ∀ x t : ℝ,
        |P N x t - Ψ ε x t| ≤
          C * (1 + |x| + |t|)^2 * (K⁻¹ + K*ε*log (2*N)^7) +
          C * ((1 + |x| + |t|)/ε)^m * N^(-c)

/-- The real scales and classical cutoffs converge to a common function.
The bound is uniform in the spatial and temporal arguments after weighting. -/
def CommonPhaseLimit (P Ψ : ℝ → ℝ → ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) : Prop :=
  ∃ (m : ℕ) (b C : ℝ), 0 < b ∧ 0 < C ∧
    (∀ᶠ N : ℝ in atTop, ∀ x t : ℝ, |P N x t - Φ x t| ≤ C * (1 + |x| + |t|)^m * N^(-b)) ∧
    (∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x t : ℝ, |Ψ ε x t - Φ x t| ≤ C * (1 + |x| + |t|)^m * ε^(1/4:ℝ))

lemma logarithm_absorption (m : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ N : ℝ in atTop, log (2*N)^m ≤ N^(a/4) := by
  have ht : Tendsto (fun N : ℝ => 2*N) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have h := (isLittleO_log_rpow_rpow_atTop (m:ℝ) (by positivity : 0 < a/4)).bound
    (by positivity : 0 < ((2:ℝ)^(a/4))⁻¹)
  filter_upwards [ht.eventually h, eventually_gt_atTop (0:ℝ)] with N hN hn
  simp only [Real.norm_eq_abs, Real.rpow_natCast, abs_of_pos
    (Real.rpow_pos_of_pos (by positivity : 0 < 2 * N) _)] at hN
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hn.le, inv_mul_cancel_left₀ (by positivity)] at hN
  exact (le_abs_self _).trans hN

private lemma localization_error {a N ε : ℝ} (ha : 0 < a) (hn : 1 ≤ N)
    (hε : 0 < ε) (hu : ε ≤ 2 * N^(-a)) (hl : log (2*N)^7 ≤ N^(a/4)) :
    (N^(a/2))⁻¹ + N^(a/2)*ε*log (2*N)^7 ≤ 3*N^(-(a/4)) := by
  have hN := zero_lt_one.trans_le hn
  have he : (N^(a/2))⁻¹ ≤ N^(-(a/4)) := by
    rw [← Real.rpow_neg hN.le]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have h' : N^(a/2)*ε*log (2*N)^7 ≤ 2*N^(-(a/4)) := by
    calc _ ≤ N^(a/2)*ε*N^(a/4) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ ≤ N^(a/2)*(2*N^(-a))*N^(a/4) := by gcongr
      _ = 2*(N^(a/2)*N^(-a)*N^(a/4)) := by ring
      _ = _ := by rw [← Real.rpow_add hN, ← Real.rpow_add hN]; congr 2; ring
  linarith only [he, h']

private lemma polynomial_error {m : ℕ} {a N ε c T : ℝ}
    (ha : 0 < a) (hc : a*((m:ℝ)+1) ≤ c) (hn : 1 ≤ N)
    (ht : 1 ≤ T) (hε : N^(-a) ≤ ε) :
    (T/ε)^m * N^(-c) ≤ T^(m+2) * N^(-(a/4)) := by
  have hN := zero_lt_one.trans_le hn
  have hT := zero_lt_one.trans_le ht
  have he' := (Real.rpow_pos_of_pos hN _).trans_le hε
  have he : T/ε ≤ T*N^a := by
    apply (div_le_div_of_nonneg_left hT.le (by positivity) hε).trans_eq
    rw [Real.rpow_neg hN.le, div_inv_eq_mul]
  calc _ ≤ (T*N^a)^m * N^(-c) := by gcongr
    _ = T^m * N^(a*m + -c) := by rw [mul_pow, ← Real.rpow_mul_natCast hN.le, Real.rpow_add hN, mul_assoc]
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ ht (by omega))
      (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) (by positivity) (by positivity)

private lemma common_width {a N M : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hn : 0 < N)
    (hm : N ≤ M) (hu : M ≤ 2*N) : M^(-a) ≤ N^(-a) ∧ N^(-a) ≤ 2*M^(-a) := by
  refine ⟨Real.rpow_le_rpow_of_nonpos hn hm (by linarith), ?_⟩
  have hp : (2:ℝ)⁻¹ ≤ 2^(-a) := by
    simpa only [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show (-1:ℝ) ≤ -a by linarith)
  calc _ = 2 * ((2:ℝ)⁻¹ * N^(-a)) := by ring
    _ ≤ 2 * ((2:ℝ)^(-a) * N^(-a)) := by gcongr
    _ = 2 * ((2*N)^(-a)) := by rw [Real.mul_rpow (by norm_num) hn.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (hn.trans_le hm) hu (by linarith)) (by norm_num)

variable {P Ψ : ℝ → ℝ → ℝ → ℝ}

private theorem comparison_window (h : PhaseComparison P Ψ) :
    ∃ (m : ℕ) (a B : ℝ), 0 < a ∧ a ≤ 1 ∧ 0 < B ∧ ∀ᶠ N : ℝ in atTop,
      ∀ ε : ℝ, N^(-a) ≤ ε → ε ≤ 2*N^(-a) → ∀ x t : ℝ,
        |P N x t - Ψ ε x t| ≤ B * (1 + |x| + |t|)^m * N^(-(a/4)) := by
  obtain ⟨m, δ, c, C, hδ, hc, hC, hr⟩ := h
  let a := min (1/5:ℝ) (min (δ/2) (c / ((m:ℝ)+1)))
  have ha : 0 < a := by unfold a; positivity
  have ha₁ : a ≤ 1/5 := min_le_left _ _
  have haδ : a < δ := lt_of_le_of_lt
    ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hac : a * ((m:ℝ)+1) ≤ c := (le_div_iff₀ (by positivity)).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  have he : Tendsto (fun N : ℝ => 2 * N^(-a)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop ha).const_mul 2
  refine ⟨m+2, a, 4*C, ha, by linarith, by positivity, ?_⟩
  filter_upwards [hr, eventually_ge_atTop (1:ℝ), logarithm_absorption 7 ha,
    (tendsto_rpow_atTop (sub_pos.mpr haδ)).eventually_ge_atTop 4,
    he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))]
    with N hrN hn hl hd hsmall ε hε hu x t
  have hN := zero_lt_one.trans_le hn
  have hε₀ := (Real.rpow_pos_of_pos hN _).trans_le hε
  have hδ' : 4 * N^(-δ) ≤ ε := by
    apply le_trans _ hε
    calc _ ≤ N^(δ-a) * N^(-δ) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = _ := by rw [← Real.rpow_add hN]; congr 1; ring
  have hk : 1 ≤ N^(a/2) := Real.one_le_rpow hn (by positivity)
  apply (hrN ε (N^(a/2)) hε₀ (hu.trans_lt hsmall) hδ' hk
    (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) x t).trans
  have hT : 1 ≤ 1 + |x| + |t| := by linarith [abs_nonneg x, abs_nonneg t]
  have hx := localization_error ha hn hε₀ hu hl
  have hy := polynomial_error ha hac hn hT hε
  have h₁ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT (show 2 ≤ m+2 by omega)) hC.le)
    (show 0 ≤ N^(-(a/4)) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hx (show 0 ≤ C * (1 + |x| + |t|)^2 by positivity)
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_left hy hC.le]

/-- The comparison with a common cutoff implies both power rates. There is
no restriction of the physical scale to integers or to a subsequence. -/
theorem PhaseComparison.common_limit (h : PhaseComparison P Ψ) :
    ∃ Φ : ℝ → ℝ → ℝ, CommonPhaseLimit P Ψ Φ := by
  obtain ⟨m, a, B, ha, ha₁, hB, hw⟩ := comparison_window h
  let F := fun N : ℝ => fun y : ℝ × ℝ => P N y.1 y.2
  let W := fun y : ℝ × ℝ => (1+|y.1|+|y.2|)^m
  have hW (y : ℝ × ℝ) : 0 ≤ W y := by unfold W; positivity
  have hc : ∀ᶠ N : ℝ in atTop, ∀ M : ℝ, N ≤ M → M ≤ 2*N → ∀ y : ℝ × ℝ,
      |F N y - F M y| ≤ (2*B) * W y * N^(-(a/4)) := by
    obtain ⟨N₀, h₀⟩ := eventually_atTop.mp hw
    filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop N₀] with N hn hN M hm hu y
    obtain ⟨h₁, h₂⟩ := common_width ha ha₁ hn hm hu
    have hx := h₀ N hN (N^(-a)) le_rfl (by linarith [Real.rpow_pos_of_pos hn (-a)]) y.1 y.2
    have hy := h₀ M (hN.trans hm) (N^(-a)) h₁ h₂ y.1 y.2
    have hz := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hn hm
      (by linarith : -(a/4) ≤ 0)) (show 0 ≤ B * W y from mul_nonneg hB.le (hW y))
    apply (abs_sub_le _ (Ψ (N^(-a)) y.1 y.2) _).trans
    rw [abs_sub_comm _ (F M y)]
    unfold F W at *
    linarith only [hx, hy, hz]
  obtain ⟨G, A, hA, hr⟩ := weighted_dyadic_limit (F := F) (W := W) (c := a/4)
    (by positivity) (by positivity : 0 < 2*B) hW hc
  refine ⟨fun x t => G (x,t), m, a/4, A+B, by positivity, by positivity, ?_, ?_⟩
  · filter_upwards [hr, eventually_gt_atTop (0:ℝ)] with N hN hn x t
    exact (hN (x,t)).trans (by unfold W; dsimp; gcongr; linarith)
  · have hh := tendsto_rpow_neg_nhdsGT_zero (by simp [ha] : -(a⁻¹) < 0)
    filter_upwards [hh.eventually hr, hh.eventually hw, self_mem_nhdsWithin]
      with ε hN hwN hε x t
    have hε' : 0 < ε := hε
    let N := ε^(-(a⁻¹))
    have he : N^(-a) = ε := by
      unfold N
      rw [← Real.rpow_mul hε'.le, neg_mul_neg, inv_mul_cancel₀ ha.ne', Real.rpow_one]
    have he' : N^(-(a/4)) = ε^(1/4:ℝ) := by
      unfold N
      rw [← Real.rpow_mul hε'.le]
      congr 1
      field_simp
    have hx := hwN ε he.le (by rw [he]; linarith) x t
    have hy := hN (x,t)
    change |P N x t - Ψ ε x t| ≤ B * (1+|x|+|t|)^m * N^(-(a/4)) at hx
    change |P N x t - G (x,t)| ≤ A * (1+|x|+|t|)^m * N^(-(a/4)) at hy
    rw [he'] at hx hy
    apply (abs_sub_le _ (P N x t) _).trans
    rw [abs_sub_comm (Ψ ε x t)]
    linarith only [hx, hy]

end Kpz.Profile
