import Kpz.Fibre.Dynamics
import Kpz.Setting.Reflect
import Kpz.Setting.Swap
import Kpz.Fibre.Spectral
import Kpz.Fibre.Anchor

/-!
# The cut identity: the variance of the charge through one bond

eq:cut-identity, first and last members:

  `(1/χ) ‖∫_0^t U_u j_0 du‖² = X₁(t) = Σ_x |x| c_t(x)`     for every `t`,

stated as `‖∫_0^t U_u 𝗑 du‖² = Σ_x |x| c_t(x)` with `𝗑 = xv q = j_0/√χ` (`cut_identity`).

The manuscript goes through `I_loc` and the fibre decomposition.  Here the proof stays in `ℋ`:

1. Continuity equation, integrated (`U_qv_sub`): with `N = ∫_0^t U_u j_0 du`,
   `U_t q_x - q_x = 𝖲^{x-1} N - 𝖲^x N` (from `Kpz.Setting.hasDerivAt_U_qv`).
2. Telescoping (`sum_U_qv`): `Σ_{x=1}^{L} (U_t q_x - q_x) = N - 𝖲^L N`.
3. Gram matrix (`re_inner_dq`): `Re ⟨U_t q_x - q_x, U_t q_y - q_y⟩ = 2χ(δ_{xy} - c_t(x-y))`.
4. Hence `‖N - 𝖲^L N‖² = 2χ Σ_m min(|m|, L) c_t(m)` (`norm_sum_dq_sq`; induction on `L` with
   `Σ_m c_t(m) = 1` and `c_t(-m) = c_t(m)`).
5. `L → ∞`: `‖N - 𝖲^L N‖² = 2‖N‖² - 2 Re ⟨N, 𝖲^L N⟩ → 2‖N‖²` because `N ⊥ 1`
   (`tendsto_inner_Sh`), and `Σ_m min(|m|, L) c_t(m) → Σ_m |m| c_t(m)` by dominated convergence.

No hypothesis is used besides `q` Hermitian, traceless and nonzero.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Filter Topology Matrix MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Transport

open Kpz.CurrentBound Kpz.Fibre Kpz.Rows Kpz.Setting

open Kpz.Lax

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-! ### The time-integrated current -/

variable (q) in
/-- `N_t = ∫_0^t U_u j_0 du`, the time-integrated current through the bond `(0,1)`. -/
def Nt (t : ℝ) : Hs d := ∫ u in (0 : ℝ)..t, U u (jv q 0)

/-- The integrated continuity equation: `U_t q_x - q_x = 𝖲^{x-1} N_t - 𝖲^x N_t`. -/
lemma U_qv_sub (x : ℤ) (t : ℝ) :
    U t (qv q x) - qv q x = ShL (x - 1) (Nt q t) - ShL x (Nt q t) := by
  have hc : Continuous fun u : ℝ => U u (jv q 0) := (swapBond d).continuous_U _
  have hi : ∀ n : ℤ, IntervalIntegrable (fun u : ℝ => ShL n (U u (jv q 0))) volume 0 t :=
    fun n => ((ShL n).continuous.comp hc).intervalIntegrable _ _
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun u => U u (qv q x))
      (ShL (x - 1) (U u (jv q 0)) - ShL x (U u (jv q 0))) u := by
    intro u _
    have h := hasDerivAt_U_qv (q := q) x u
    have e : U u (jv q (x - 1) - jv q x)
        = ShL (x - 1) (U u (jv q 0)) - ShL x (U u (jv q 0)) := by
      rw [map_sub, ShL_apply, ShL_apply, ← (swapBond d).U_Sh, ← (swapBond d).U_Sh, Sh_jv, Sh_jv, zero_add, zero_add]
    rwa [e] at h
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hi (x - 1)).sub (hi x))
  rw [(swapBond d).U_zero] at h
  rw [← h, intervalIntegral.integral_sub (hi _) (hi _),
    ContinuousLinearMap.intervalIntegral_comp_comm _ (hc.intervalIntegrable _ _),
    ContinuousLinearMap.intervalIntegral_comp_comm _ (hc.intervalIntegrable _ _)]
  rfl

/-- Telescoping: `Σ_{x=1}^{L} (U_t q_x - q_x) = N_t - 𝖲^L N_t`. -/
lemma sum_U_qv (t : ℝ) (L : ℕ) :
    ∑ i ∈ Finset.range L, (U t (qv q ((i : ℤ) + 1)) - qv q ((i : ℤ) + 1))
      = Nt q t - ShL (L : ℤ) (Nt q t) := by
  have h : ∀ i : ℕ, U t (qv q ((i : ℤ) + 1)) - qv q ((i : ℤ) + 1)
      = ShL (i : ℤ) (Nt q t) - ShL ((i + 1 : ℕ) : ℤ) (Nt q t) := by
    intro i
    have e1 : (i : ℤ) + 1 - 1 = (i : ℤ) := by ring
    have e2 : ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 := by push_cast; ring
    rw [U_qv_sub, e1, e2]
  rw [Finset.sum_congr rfl (fun i _ => h i),
    Finset.sum_range_sub' (fun i : ℕ => ShL (i : ℤ) (Nt q t))]
  simp [Sh_zero]

/-- `N_t ⊥ 1`. -/
lemma Nt_mem_H0 (t : ℝ) : Nt q t ∈ H0 := by
  rw [mem_H0]
  have h1 := tau_eq_inner (Nt q t)
  unfold tau at h1
  rw [h1]
  have hc : Continuous fun u : ℝ => U u (jv q 0) := (swapBond d).continuous_U _
  have h2 := ContinuousLinearMap.intervalIntegral_comp_comm (μ := volume)
    (innerSL ℂ (Setting.one : Hs d)) (hc.intervalIntegrable 0 t)
  have h3 : ∀ u : ℝ, innerSL ℂ (Setting.one : Hs d) (U u (jv q 0)) = 0 := by
    intro u
    rw [innerSL_apply_apply, (swapBond d).inner_one_U, ← tau_eq_inner]
    rw [← jv_swap]; exact (swapBond d).jv_mem_H0 (swap_conserves q) 0
  simp only [h3, intervalIntegral.integral_zero] at h2
  rw [← innerSL_apply_apply, Nt, ← h2]

/-! ### Decay of `⟨v, 𝖲^L v⟩` on `ℋ_0` -/

/-- For `v ⊥ 1`: `⟨v, 𝖲^L v⟩ → 0` as `L → ∞`. -/
lemma tendsto_inner_Sh {v : Hs d} (hv : v ∈ H0) :
    Tendsto (fun L : ℕ => ⟪v, Sh (L : ℤ) v⟫_ℂ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * (2 * ‖v‖ + 1) < ε := by
    refine ⟨ε / (2 * (2 * ‖v‖ + 1)), by positivity, ?_⟩
    have h1 : ε / (2 * (2 * ‖v‖ + 1)) * (2 * ‖v‖ + 1) = ε / 2 := by field_simp
    rw [h1]; linarith
  obtain ⟨N, hN⟩ := ((Metric.tendsto_nhds.1 (tendsto_EL_box v)) δ hδ0).exists
  obtain ⟨a, ha⟩ : ∃ a : Hs d, a = EL (Iv (-(N : ℤ)) (2 * N + 1)) v := ⟨_, rfl⟩
  have haL0 : a ∈ L0 d := by rw [ha]; exact ⟨⟨N, EL_mem _ _⟩, EL_mem_H0 _ hv⟩
  have hav : ‖a - v‖ < δ := by rw [ha, ← dist_eq_norm]; exact hN
  have hale : ‖a‖ ≤ ‖v‖ := by rw [ha]; exact norm_EL_le _ _
  have hsum := (swapBond d).corr_norm_summable haL0 haL0.1 0
  have hz : Tendsto (fun L : ℕ => ‖⟪a, U 0 (Sh (L : ℤ) a)⟫_ℂ‖) atTop (𝓝 0) := by
    have h1 := hsum.tendsto_cofinite_zero
    have h2 := h1.comp (Nat.cast_injective (R := ℤ)).tendsto_cofinite
    rwa [Nat.cofinite_eq_atTop] at h2
  obtain ⟨L₀, hL₀⟩ := (Metric.tendsto_atTop.1 hz) δ hδ0
  refine ⟨L₀, fun L hL => ?_⟩
  rw [dist_zero_right]
  have h3 := hL₀ L hL
  rw [dist_zero_right, norm_norm, (swapBond d).U_zero] at h3
  have e : ⟪v, Sh (L : ℤ) v⟫_ℂ
      = ⟪v - a, Sh (L : ℤ) v⟫_ℂ + ⟪a, Sh (L : ℤ) (v - a)⟫_ℂ + ⟪a, Sh (L : ℤ) a⟫_ℂ := by
    rw [map_sub, inner_sub_left, inner_sub_right]; ring
  rw [e]
  have b1 : ‖⟪v - a, Sh (L : ℤ) v⟫_ℂ‖ ≤ δ * ‖v‖ :=
    (norm_inner_le_norm _ _).trans (by
      rw [(Sh (L : ℤ)).norm_map, norm_sub_rev]
      exact mul_le_mul_of_nonneg_right hav.le (norm_nonneg _))
  have b2 : ‖⟪a, Sh (L : ℤ) (v - a)⟫_ℂ‖ ≤ ‖v‖ * δ :=
    (norm_inner_le_norm _ _).trans (by
      rw [(Sh (L : ℤ)).norm_map, norm_sub_rev]
      exact mul_le_mul hale hav.le (norm_nonneg _) (norm_nonneg _))
  calc ‖⟪v - a, Sh (L : ℤ) v⟫_ℂ + ⟪a, Sh (L : ℤ) (v - a)⟫_ℂ + ⟪a, Sh (L : ℤ) a⟫_ℂ‖
      ≤ ‖⟪v - a, Sh (L : ℤ) v⟫_ℂ‖ + ‖⟪a, Sh (L : ℤ) (v - a)⟫_ℂ‖ + ‖⟪a, Sh (L : ℤ) a⟫_ℂ‖ :=
        norm_add₃_le
    _ ≤ δ * ‖v‖ + ‖v‖ * δ + δ := by linarith
    _ < ε := by nlinarith

/-! ### The Gram matrix of the charge displacements -/

lemma inner_qv_U_qv (x y : ℤ) (t : ℝ) :
    ⟪qv q x, U t (qv q y)⟫_ℂ = ⟪qv q (x - y), U t (qv q 0)⟫_ℂ := by
  have e1 : qv q x = Sh y (qv q (x - y)) := by rw [Sh_qv]; congr 1; ring
  have e2 : qv q y = Sh y (qv q 0) := by rw [Sh_qv, zero_add]
  rw [e1, e2, (swapBond d).U_Sh, (Sh y).inner_map_map]

lemma re_inner_qv_U_qv (hqH : qᴴ = q) (hq0 : q ≠ 0) (x y : ℤ) (t : ℝ) :
    (⟪qv q x, U t (qv q y)⟫_ℂ).re = chi q * ct q t (x - y) := by
  rw [inner_qv_U_qv]
  unfold ct Kpz.Setting.Bond.ct
  have := (chi_pos hqH hq0).ne'
  field_simp

lemma inner_qv_qv (hqH : qᴴ = q) (hq : trace q = 0) (x y : ℤ) :
    ⟪qv q x, qv q y⟫_ℂ = if x = y then ((chi q : ℝ) : ℂ) else 0 := by
  have h := (swapBond d).corr_zero hqH hq (x - y)
  rw [← inner_qv_U_qv x y 0, (swapBond d).U_zero] at h
  rw [h]
  simp only [sub_eq_zero]

/-- `Re ⟨U_t q_x - q_x, U_t q_y - q_y⟩ = 2χ (δ_{xy} - c_t(x-y))`. -/
lemma re_inner_dq (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (t : ℝ) (x y : ℤ) :
    (⟪U t (qv q x) - qv q x, U t (qv q y) - qv q y⟫_ℂ).re
      = 2 * chi q * ((if x = y then 1 else 0) - ct q t (x - y)) := by
  have h1 : (⟪U t (qv q x), qv q y⟫_ℂ).re = chi q * ct q t (x - y) := by
    rw [← inner_conj_symm, Complex.conj_re, re_inner_qv_U_qv hqH hq0,
      show y - x = -(x - y) by ring, ct_even]
  have h2 := re_inner_qv_U_qv hqH hq0 x y t
  rw [inner_sub_left, inner_sub_right, inner_sub_right, (swapBond d).inner_U, inner_qv_qv hqH hq]
  simp only [Complex.sub_re]
  rw [h1, h2]
  split_ifs <;> simp <;> ring

/-! ### Sums -/

/-- `‖Σ_{i ≤ L} v_i‖² = ‖Σ_{i < L} v_i‖² + γ_0 + 2 Σ_{n=1}^{L} γ_n` when
`Re ⟨v_i, v_{i+n}⟩ = γ_n`. -/
lemma norm_sum_succ_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : ℕ → E) (γ : ℕ → ℝ) (h : ∀ i n : ℕ, (⟪v i, v (i + n)⟫_ℂ).re = γ n) (L : ℕ) :
    ‖∑ i ∈ Finset.range (L + 1), v i‖ ^ 2
      = ‖∑ i ∈ Finset.range L, v i‖ ^ 2 + γ 0 + 2 * ∑ n ∈ Finset.range L, γ (n + 1) := by
  have h1 : RCLike.re ⟪∑ i ∈ Finset.range L, v i, v L⟫_ℂ
      = ∑ n ∈ Finset.range L, γ (n + 1) := by
    rw [sum_inner, map_sum, ← Finset.sum_range_reflect (fun n => γ (n + 1)) L]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have e1 : L - 1 - i + 1 = L - i := by omega
    have h2 := h i (L - i)
    rw [show i + (L - i) = L by omega] at h2
    rw [e1]
    exact h2
  have h2 : ‖v L‖ ^ 2 = γ 0 := by
    have h3 := h L 0
    rw [add_zero] at h3
    rw [← h3]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) (v L)).symm
  rw [Finset.sum_range_succ, @norm_add_sq ℂ, h1, h2]
  ring

/-- `Σ_{|m| ≤ L} c(m) = c(0) + 2 Σ_{n=1}^{L} c(n)` for even `c`. -/
lemma sum_Icc_even (c : ℤ → ℝ) (hev : ∀ m, c (-m) = c m) (L : ℕ) :
    ∑ m ∈ Finset.Icc (-(L : ℤ)) L, c m = c 0 + 2 * ∑ n ∈ Finset.range L, c ((n : ℤ) + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have e : Finset.Icc (-((L + 1 : ℕ) : ℤ)) ((L + 1 : ℕ) : ℤ)
        = insert ((L : ℤ) + 1) (insert (-((L : ℤ) + 1)) (Finset.Icc (-(L : ℤ)) L)) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      push_cast
      omega
    have n1 : (-((L : ℤ) + 1)) ∉ Finset.Icc (-(L : ℤ)) L := by
      simp only [Finset.mem_Icc]; omega
    have n2 : ((L : ℤ) + 1) ∉ insert (-((L : ℤ) + 1)) (Finset.Icc (-(L : ℤ)) L) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [e, Finset.sum_insert n2, Finset.sum_insert n1, ih, Finset.sum_range_succ, hev]
    ring

/-- `Σ_m min(|m|, L+1) c(m) = Σ_m min(|m|, L) c(m) + (Σ_m c(m) - Σ_{|m| ≤ L} c(m))`. -/
lemma tsum_min_succ (c : ℤ → ℝ) (hs : Summable c)
    (hs1 : Summable fun m : ℤ => |(m : ℝ)| * |c m|) (L : ℕ) :
    ∑' m : ℤ, min |(m : ℝ)| ((L + 1 : ℕ) : ℝ) * c m
      = ∑' m : ℤ, min |(m : ℝ)| (L : ℝ) * c m
        + (∑' m : ℤ, c m - ∑ m ∈ Finset.Icc (-(L : ℤ)) L, c m) := by
  obtain ⟨g, hg⟩ : ∃ g : ℤ → ℝ, g = fun m => if m ∈ Finset.Icc (-(L : ℤ)) L then c m else 0 :=
    ⟨_, rfl⟩
  have hgs : Summable g := by
    refine summable_of_ne_finset_zero (s := Finset.Icc (-(L : ℤ)) L) fun m hm => ?_
    rw [hg]; exact if_neg hm
  have hgsum : ∑' m : ℤ, g m = ∑ m ∈ Finset.Icc (-(L : ℤ)) L, c m := by
    rw [tsum_eq_sum (s := Finset.Icc (-(L : ℤ)) L) (fun m hm => by rw [hg]; exact if_neg hm)]
    exact Finset.sum_congr rfl fun m hm => by rw [hg]; exact if_pos hm
  have ha : Summable fun m : ℤ => min |(m : ℝ)| (L : ℝ) * c m :=
    Summable.of_norm_bounded hs1 (fun m => by
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_of_nonneg (le_min (abs_nonneg _) (Nat.cast_nonneg L))]
      exact min_le_left _ _)
  have hpt : ∀ m : ℤ, min |(m : ℝ)| ((L + 1 : ℕ) : ℝ) * c m
      = min |(m : ℝ)| (L : ℝ) * c m + (c m - g m) := by
    intro m
    rw [hg]
    by_cases hm : m ∈ Finset.Icc (-(L : ℤ)) L
    · have h1 : |m| ≤ (L : ℤ) := abs_le.2 (Finset.mem_Icc.1 hm)
      have h2 : |(m : ℝ)| ≤ (L : ℝ) := by exact_mod_cast h1
      simp only [if_pos hm]
      rw [min_eq_left h2, min_eq_left (h2.trans (by push_cast; linarith))]
      ring
    · have h1 : (L : ℤ) + 1 ≤ |m| := by
        by_contra hcon
        exact hm (Finset.mem_Icc.2 (abs_le.1 (by omega)))
      have h2 : ((L : ℝ) + 1) ≤ |(m : ℝ)| := by exact_mod_cast h1
      simp only [if_neg hm]
      rw [min_eq_right (by push_cast; linarith), min_eq_right (by linarith)]
      push_cast
      ring
  calc ∑' m : ℤ, min |(m : ℝ)| ((L + 1 : ℕ) : ℝ) * c m
      = ∑' m : ℤ, (min |(m : ℝ)| (L : ℝ) * c m + (c m - g m)) := tsum_congr hpt
    _ = ∑' m : ℤ, min |(m : ℝ)| (L : ℝ) * c m + (∑' m : ℤ, c m - ∑' m : ℤ, g m) := by
        rw [Summable.tsum_add ha (hs.sub hgs), Summable.tsum_sub hs hgs]
    _ = _ := by rw [hgsum]

/-- `Σ_m min(|m|, L) c(m) → Σ_m |m| c(m)` as `L → ∞`. -/
lemma tendsto_tsum_min (c : ℤ → ℝ) (hs1 : Summable fun m : ℤ => |(m : ℝ)| * |c m|) :
    Tendsto (fun L : ℕ => ∑' m : ℤ, min |(m : ℝ)| (L : ℝ) * c m) atTop
      (𝓝 (∑' m : ℤ, |(m : ℝ)| * c m)) := by
  refine tendsto_tsum_of_dominated_convergence (bound := fun m : ℤ => |(m : ℝ)| * |c m|) hs1
    (fun m => ?_) (Eventually.of_forall fun L m => ?_)
  · obtain ⟨N, hN⟩ := exists_nat_ge |(m : ℝ)|
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with L hL
    have h1 : |(m : ℝ)| ≤ (L : ℝ) := hN.trans (by exact_mod_cast hL)
    rw [min_eq_left h1]
  · rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_of_nonneg (le_min (abs_nonneg _) (Nat.cast_nonneg L))]
    exact min_le_left _ _

/-! ### The cut identity -/

/-- `‖Σ_{x=1}^{L} (U_t q_x - q_x)‖² = 2χ Σ_m min(|m|, L) c_t(m)`. -/
lemma norm_sum_dq_sq (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (t : ℝ) (L : ℕ) :
    ‖∑ i ∈ Finset.range L, (U t (qv q ((i : ℤ) + 1)) - qv q ((i : ℤ) + 1))‖ ^ 2
      = 2 * chi q * ∑' m : ℤ, min |(m : ℝ)| (L : ℝ) * ct q t m := by
  have hs : Summable fun m : ℤ => ct q t m :=
    Summable.of_norm_bounded ((swapBond d).ct_summable hq t) (fun m => by
      rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg (ct q t m), sq_nonneg (m : ℝ)])
  have hs1 : Summable fun m : ℤ => |(m : ℝ)| * |ct q t m| :=
    Summable.of_nonneg_of_le (fun m => by positivity) (fun m => by
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      nlinarith [sq_abs (m : ℝ), sq_nonneg (|(m : ℝ)| - 1)]) ((swapBond d).ct_summable hq t)
  induction L with
  | zero =>
    have h0 : ∀ m : ℤ, min |(m : ℝ)| ((0 : ℕ) : ℝ) * ct q t m = 0 := fun m => by
      rw [Nat.cast_zero, min_eq_right (abs_nonneg _), zero_mul]
    simp only [h0, tsum_zero, Finset.range_zero, Finset.sum_empty, norm_zero]
    norm_num
  | succ L ih =>
    have hγ : ∀ i n : ℕ,
        (⟪U t (qv q ((i : ℤ) + 1)) - qv q ((i : ℤ) + 1),
          U t (qv q (((i + n : ℕ) : ℤ) + 1)) - qv q (((i + n : ℕ) : ℤ) + 1)⟫_ℂ).re
          = 2 * chi q * ((if n = 0 then 1 else 0) - ct q t n) := by
      intro i n
      rw [re_inner_dq hqH hq0 hq]
      have e1 : (i : ℤ) + 1 - (((i + n : ℕ) : ℤ) + 1) = -(n : ℤ) := by push_cast; ring
      have e2 : ((i : ℤ) + 1 = ((i + n : ℕ) : ℤ) + 1) ↔ n = 0 := by
        push_cast; omega
      rw [e1, ct_even]
      simp only [e2]
    rw [norm_sum_succ_sq (fun i : ℕ => U t (qv q ((i : ℤ) + 1)) - qv q ((i : ℤ) + 1))
      (fun n : ℕ => 2 * chi q * ((if n = 0 then 1 else 0) - ct q t n)) hγ L, ih,
      tsum_min_succ (fun m => ct q t m) hs hs1 L, Kpz.Setting.ct_sum hqH hq0 hq t,
      sum_Icc_even (fun m => ct q t m) (fun m => ct_even t m) L]
    have e3 : ∑ n ∈ Finset.range L,
        2 * chi q * ((if n + 1 = 0 then (1 : ℝ) else 0) - ct q t ((n + 1 : ℕ) : ℤ))
        = -(2 * chi q * ∑ n ∈ Finset.range L, ct q t ((n : ℤ) + 1)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [if_neg (Nat.succ_ne_zero n)]
      push_cast
      ring
    rw [e3]
    simp only [↓reduceIte, Nat.cast_zero]
    ring

/-- `‖N_t‖² = χ Σ_x |x| c_t(x)`. -/
theorem norm_Nt_sq (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (t : ℝ) :
    ‖Nt q t‖ ^ 2 = chi q * ∑' x : ℤ, |(x : ℝ)| * ct q t x := by
  have hs1 : Summable fun m : ℤ => |(m : ℝ)| * |ct q t m| :=
    Summable.of_nonneg_of_le (fun m => by positivity) (fun m => by
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      nlinarith [sq_abs (m : ℝ), sq_nonneg (|(m : ℝ)| - 1)]) ((swapBond d).ct_summable hq t)
  have hL : ∀ L : ℕ, 2 * ‖Nt q t‖ ^ 2 - 2 * (⟪Nt q t, Sh (L : ℤ) (Nt q t)⟫_ℂ).re
      = 2 * chi q * ∑' m : ℤ, min |(m : ℝ)| (L : ℝ) * ct q t m := by
    intro L
    rw [← norm_sum_dq_sq hqH hq0 hq t L, sum_U_qv, ShL_apply, ← norm_sub_rev,
      norm_sub_sq_of_norm_eq ((Sh (L : ℤ)).norm_map (Nt q t))]
  have h1 : Tendsto (fun L : ℕ => 2 * ‖Nt q t‖ ^ 2 - 2 * (⟪Nt q t, Sh (L : ℤ) (Nt q t)⟫_ℂ).re)
      atTop (𝓝 (2 * ‖Nt q t‖ ^ 2 - 2 * (0 : ℂ).re)) :=
    tendsto_const_nhds.sub
      (((Complex.continuous_re.tendsto 0).comp (tendsto_inner_Sh (Nt_mem_H0 t))).const_mul 2)
  have h2 : Tendsto (fun L : ℕ => 2 * ‖Nt q t‖ ^ 2 - 2 * (⟪Nt q t, Sh (L : ℤ) (Nt q t)⟫_ℂ).re)
      atTop (𝓝 (2 * chi q * ∑' m : ℤ, |(m : ℝ)| * ct q t m)) := by
    simp only [hL]
    exact (tendsto_tsum_min (fun m => ct q t m) hs1).const_mul _
  have h3 := tendsto_nhds_unique h1 h2
  rw [Complex.zero_re] at h3
  linarith

/-- **eq:cut-identity**, first and last members: for every traceless Hermitian
`q ≠ 0` and every real `t`,
`‖∫_0^t U_u 𝗑 du‖² = Σ_x |x| c_t(x) = X₁(t)`, where `𝗑 = xv q = j_0/√χ` is the normalized
current through the bond `(0,1)` and the integral is the Bochner integral in `ℋ`.  The left
side is `(1/χ) ‖∫_0^t U_u j_0 du‖²`, the variance (in the tracial state) of the charge
transferred through the bond in time `t`, divided by `χ`. -/
theorem cut_identity (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (t : ℝ) :
    ‖∫ u in (0 : ℝ)..t, U u (xv q)‖ ^ 2 = ∑' x : ℤ, |(x : ℝ)| * ct q t x := by
  have hχ := chi_pos hqH hq0
  have e : ∫ u in (0 : ℝ)..t, U u (xv q)
      = (((Real.sqrt (chi q) : ℝ) : ℂ))⁻¹ • Nt q t := by
    unfold Nt
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    show U u (xv q) = (((Real.sqrt (chi q) : ℝ) : ℂ))⁻¹ • U u (jv q 0)
    rw [xv_eq, map_smul]
  rw [e, norm_smul, mul_pow, norm_Nt_sq hqH hq0 hq, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hχ.le]
  field_simp

end Kpz.Transport
