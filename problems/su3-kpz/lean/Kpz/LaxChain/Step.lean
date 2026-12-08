import Kpz.LaxChain.FibreBasic
import Kpz.Estimates

/-!
# One row step: the common core of lem:improve and of the endpoint induction

At a good `k` (`LFibre`), let `G` be a product of Fejér averages with `‖G(k)x_k‖² ≤ W₁⁻¹`.
Localize `G^*G𝗑` (prop:localize-products) and bound the overlaps
`a_n = ⟨G(k)x_k, T_s(k)^n G(k)x_k⟩ = ⟨(G^*G𝗑)[k], T_s(k)^n x_k⟩` by cor:mixed for
`n₀ ≤ n < N`, and by `|a_n| ≤ W₁⁻¹` for `n < n₀`; lem:fejer then bounds
`‖F_{s,N}(k)G(k)x_k‖²`. This is the computation in the proofs of lem:improve and of eq:endpoint, with the
constants of `LConsts` (proof of thm:lax-family): `√ι = ‖x_k‖`, `A ρ^n`, `A √R₀ α_n` and `α_n ≤ C_fr n/s²`.
-/

set_option linter.unusedSectionVars false

noncomputable section

open Real MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace Kpz.LaxChain

open Kpz.CurrentBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace LFibre

variable {c : LConsts} {k : ℝ} {I S : Measure ℝ} (F : LFibre c H k I S)

/-- `a_n = ⟨G x, T^n G x⟩ = ⟨G^* G x, T^n x⟩` (proof of lem:improve). -/
lemma an_eq (G : List (ℕ × ℕ)) (hG : c.LValid G) (s : ℕ) (hs : 1 ≤ s) (n : ℕ) :
    ⟪prodOp F.T G F.x, (F.T s ^ n) (prodOp F.T G F.x)⟫_ℂ
      = ⟪ContinuousLinearMap.adjoint (prodOp F.T G) (prodOp F.T G F.x), (F.T s ^ n) F.x⟫_ℂ := by
  rw [ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.mul_apply, ((F.commute_T_prodOp s hs G hG).pow_left n).eq]

/-- The step bound. -/
theorem step (hI : I univ = ENNReal.ofReal c.ι) (G : List (ℕ × ℕ)) (hG : c.LValid G) (W₁ : ℝ) (hW₁ : 0 < W₁)
    (hGx : ‖prodOp F.T G F.x‖ ^ 2 ≤ W₁⁻¹) (β Υ : ℕ) (hβ : 1 ≤ β) (hΥ : 3 ≤ Υ)
    (hB : cost G ≤ Υ) (hsΥ : ∀ p ∈ G, p.1 ≤ Υ) :
    ∃ R₀ : ℕ, 2 ≤ R₀ ∧
      (R₀ : ℝ) ≤ max 2 (c.Cloc * β * (Real.log Υ) ^ 2 * (1 + (cost G : ℝ))) ∧
      ∀ s J N n₀ : ℕ, c.s0 ≤ s → 2 ≤ J → c.lam R₀ s J ≤ c.eps0 →
        ((J : ℝ) + 1) / Real.sqrt ((s : ℝ) + 1) ≤ c.eps0 → 1 ≤ N →
        ‖prodOp F.T ((s, N) :: G) F.x‖ ^ 2 ≤ (1 + 2 * n₀) / (N * W₁)
          + 2 * (Real.sqrt c.ι * ((Υ : ℝ) ^ β)⁻¹ + (Real.sqrt W₁⁻¹ + ((Υ : ℝ) ^ β)⁻¹) *
            (c.A * c.ρ ^ n₀
              + c.Cblk * Real.sqrt ((R₀ : ℝ) + 1) * c.lam R₀ s J ^ ((J : ℝ) / 2)
              + c.A * Real.sqrt R₀ * (c.Cfr * N / (s : ℝ) ^ 2))) := by
  obtain ⟨R₀, hR₀2, hR₀le, o, ho, hmix⟩ := F.localize_mixed G β Υ hG hβ hΥ hB hsΥ
  refine ⟨R₀, hR₀2, hR₀le, ?_⟩
  intro s J N n₀ hs0 hJ hlam heps hN
  have hs : 1 ≤ s := c.one_le_s0.trans hs0
  set y := prodOp F.T G F.x with hy_def
  set w := ContinuousLinearMap.adjoint (prodOp F.T G) y with hw_def
  set ε : ℝ := ((Υ : ℝ) ^ β)⁻¹ with hε_def
  set Br : ℝ := c.A * c.ρ ^ n₀
      + c.Cblk * Real.sqrt ((R₀ : ℝ) + 1) * c.lam R₀ s J ^ ((J : ℝ) / 2)
      + c.A * Real.sqrt R₀ * (c.Cfr * N / (s : ℝ) ^ 2) with hBr_def
  set A : ℝ := Real.sqrt c.ι * ε + (Real.sqrt W₁⁻¹ + ε) * Br with hA_def
  have hε : 0 ≤ ε := by positivity
  have hBr : 0 ≤ Br := by
    have := c.Cblk_nonneg
    have := c.lam_nonneg R₀ s J
    have := c.ρ_pos
    have := c.A_pos
    have := c.Cfr_nonneg
    positivity
  have hA : 0 ≤ A := by positivity
  have hy : ‖y‖ ≤ Real.sqrt W₁⁻¹ := Real.le_sqrt_of_sq_le hGx
  have hxn : ‖F.x‖ = Real.sqrt c.ι := F.norm_x hI
  have hGn : ‖prodOp F.T G‖ ≤ 1 := norm_prodOp_le_one F.T F.T_norm G hG.valid
  have hw : ‖w‖ ≤ ‖y‖ := by
    apply norm_apply_le_of_norm_le_one
    rw [ContinuousLinearMap.adjoint.norm_map]; exact hGn
  have hTn : ∀ n, ‖F.T s ^ n‖ ≤ 1 := norm_pow_le_one _ (F.T_norm s hs)
  -- termwise bound
  have hterm : ∀ n ∈ Finset.Ico 1 N,
      ‖⟪y, (F.T s ^ n) y⟫_ℂ‖ ≤ (if n < n₀ then W₁⁻¹ else 0) + A := by
    intro n hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Ico.mp hn
    by_cases hlt : n < n₀
    · rw [if_pos hlt]
      have : ‖⟪y, (F.T s ^ n) y⟫_ℂ‖ ≤ ‖y‖ ^ 2 := by
        calc ‖⟪y, (F.T s ^ n) y⟫_ℂ‖ ≤ ‖y‖ * ‖(F.T s ^ n) y‖ := norm_inner_le_norm _ _
          _ ≤ ‖y‖ * ‖y‖ := by gcongr; exact norm_apply_le_of_norm_le_one _ (hTn n) y
          _ = ‖y‖ ^ 2 := by ring
      linarith
    · rw [if_neg hlt, zero_add]
      have hn₀ : n₀ ≤ n := not_lt.mp hlt
      have han := F.an_eq G hG s hs n
      rw [← hy_def, ← hw_def] at han
      rw [han]
      have hsplit : ⟪w, (F.T s ^ n) F.x⟫_ℂ = ⟪w - o, (F.T s ^ n) F.x⟫_ℂ + ⟪o, (F.T s ^ n) F.x⟫_ℂ := by
        rw [← inner_add_left]; congr 1; abel
      have h1 : ‖⟪w - o, (F.T s ^ n) F.x⟫_ℂ‖ ≤ Real.sqrt c.ι * ε := by
        calc ‖⟪w - o, (F.T s ^ n) F.x⟫_ℂ‖ ≤ ‖w - o‖ * ‖(F.T s ^ n) F.x‖ := norm_inner_le_norm _ _
          _ ≤ ε * Real.sqrt c.ι := by
              refine mul_le_mul ho ?_ (norm_nonneg _) hε
              rw [← hxn]; exact norm_apply_le_of_norm_le_one _ (hTn n) _
          _ = Real.sqrt c.ι * ε := by ring
      have ho_n : ‖o‖ ≤ Real.sqrt W₁⁻¹ + ε := by
        calc ‖o‖ = ‖w - (w - o)‖ := by congr 1; abel
          _ ≤ ‖w‖ + ‖w - o‖ := norm_sub_le _ _
          _ ≤ Real.sqrt W₁⁻¹ + ε := add_le_add (hw.trans hy) ho
      have hbr : c.A * c.ρ ^ n
          + c.Cblk * Real.sqrt ((R₀ : ℝ) + 1) * c.lam R₀ s J ^ ((J : ℝ) / 2)
          + c.A * Real.sqrt R₀ * c.alpha s n ≤ Br := by
        have hρ : c.ρ ^ n ≤ c.ρ ^ n₀ :=
          pow_le_pow_of_le_one c.ρ_nonneg c.ρ_lt_one.le hn₀
        have hα : c.alpha s n ≤ c.Cfr * N / (s : ℝ) ^ 2 := by
          refine (c.alpha_le s n hs).trans ?_
          have : (n : ℝ) ≤ N := by exact_mod_cast hnN.le
          have := c.Cfr_nonneg
          exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
        have := c.A_pos
        simp only [hBr_def]
        gcongr
      have h2 := hmix s J n hs0 hJ hlam heps hn1
      have hbr0 : 0 ≤ c.A * c.ρ ^ n
          + c.Cblk * Real.sqrt ((R₀ : ℝ) + 1) * c.lam R₀ s J ^ ((J : ℝ) / 2)
          + c.A * Real.sqrt R₀ * c.alpha s n := by
        have := c.Cblk_nonneg
        have := c.lam_nonneg R₀ s J
        have := c.ρ_pos
        have := c.A_pos
        have := c.alpha_nonneg s n hs
        positivity
      rw [hsplit]
      calc ‖⟪w - o, (F.T s ^ n) F.x⟫_ℂ + ⟪o, (F.T s ^ n) F.x⟫_ℂ‖
          ≤ ‖⟪w - o, (F.T s ^ n) F.x⟫_ℂ‖ + ‖⟪o, (F.T s ^ n) F.x⟫_ℂ‖ := norm_add_le _ _
        _ ≤ Real.sqrt c.ι * ε + (Real.sqrt W₁⁻¹ + ε) * Br := by
            refine add_le_add h1 (h2.trans ?_)
            exact mul_le_mul ho_n hbr hbr0 (by positivity)
        _ = A := rfl
  -- the sum
  have hs1 : ∑ n ∈ Finset.Ico 1 N, (if n < n₀ then W₁⁻¹ else 0) ≤ n₀ * W₁⁻¹ := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.Ico 1 N).filter (· < n₀)).card ≤ n₀ := by
      calc ((Finset.Ico 1 N).filter (· < n₀)).card ≤ (Finset.range n₀).card := by
            apply Finset.card_le_card
            intro n hn
            simp only [Finset.mem_filter] at hn
            exact Finset.mem_range.mpr hn.2
        _ = n₀ := Finset.card_range n₀
    have : (((Finset.Ico 1 N).filter (· < n₀)).card : ℝ) ≤ n₀ := by exact_mod_cast hcard
    have hW : 0 ≤ W₁⁻¹ := by positivity
    exact mul_le_mul_of_nonneg_right this hW
  have hs2 : ∑ n ∈ Finset.Ico 1 N, A ≤ N * A := by
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
    have : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
    exact mul_le_mul_of_nonneg_right this hA
  have hsum : ∑ n ∈ Finset.Ico 1 N, ‖⟪y, (F.T s ^ n) y⟫_ℂ‖ ≤ n₀ * W₁⁻¹ + N * A := by
    calc ∑ n ∈ Finset.Ico 1 N, ‖⟪y, (F.T s ^ n) y⟫_ℂ‖
        ≤ ∑ n ∈ Finset.Ico 1 N, ((if n < n₀ then W₁⁻¹ else 0) + A) := Finset.sum_le_sum hterm
      _ = ∑ n ∈ Finset.Ico 1 N, (if n < n₀ then W₁⁻¹ else 0) + ∑ n ∈ Finset.Ico 1 N, A :=
          Finset.sum_add_distrib
      _ ≤ n₀ * W₁⁻¹ + N * A := add_le_add hs1 hs2
  have hfe := fejer_bound (F.T s) (F.T_norm s hs) y N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hprod : prodOp F.T ((s, N) :: G) F.x = fejer (F.T s) N y := by
    simp [prodOp, hy_def]
  rw [hprod]
  have hy2 : ‖y‖ ^ 2 ≤ W₁⁻¹ := hGx
  calc ‖fejer (F.T s) N y‖ ^ 2
      ≤ (N : ℝ)⁻¹ * ‖y‖ ^ 2 + 2 * (N : ℝ)⁻¹ * ∑ n ∈ Finset.Ico 1 N, ‖⟪y, (F.T s ^ n) y⟫_ℂ‖ := hfe
    _ ≤ (N : ℝ)⁻¹ * W₁⁻¹ + 2 * (N : ℝ)⁻¹ * (n₀ * W₁⁻¹ + N * A) := by gcongr
    _ = (1 + 2 * n₀) / (N * W₁) + 2 * A := by field_simp <;> ring

end LFibre

end Kpz.LaxChain
