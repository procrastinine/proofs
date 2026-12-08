import Kpz.LaxChain.Attainable

/-!
# The step of the endpoint induction eq:endpoint-induction, with explicit cost

At a good fibre (`LFibre`), from a product `G` with `‖G(k)x_k‖² ≤ W₁⁻¹` and any `W₂ ≥ W₁ ≥ 1`,
one more Fejér average `F_{s,N}` gives `‖F_{s,N}G(k)x_k‖² ≤ W₂⁻¹` at cost
`B(G) + A [(W₂/W₁)(1+B(G)) ℓ^{11} + W₂ (W₂/W₁)² ℓ³ √((1+B(G))/W₁)]`,
`ℓ = log(3 + W₂ + B(G))`, with `A` depending only on the constants. Parameters as in the
manuscript: `Υ = ⌈U⌉`, `J = ⌈C₅ℓ⌉`, `N = ⌈C₆(W₂/W₁)ℓ⌉`,
`s = ⌈(C₇[rℓ⁸ + W₂N√(r/W₁)])^{1/2}⌉`, `U = 3 + W₂ + B(G)` (the manuscript's
`e + W_i + B(G_{i-1})`, with `3` in place of `e`), and, for the constants of `LConsts`
(proof of thm:lax-family): the localization exponent `β = ⌈8√ι⌉ + 4` (so that `√ι Υ^{-β}` is small),
`n₀ = ⌈(6 + 32A) ℓ/log(1/ρ)⌉` (so that `A ρ^{n₀}` is small), and `C₇` also dominates
`32 A C_fr + 1` and `s₀²` (so that the new row has `s ≥ s₀`).
-/

set_option linter.unusedSectionVars false

noncomputable section

open Real MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal

namespace Kpz.LaxChain

set_option maxHeartbeats 4000000 in
/-- The endpoint step with explicit cost. -/
theorem step_explicit (c : LConsts) : ∃ A : ℝ, 0 < A ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (k : ℝ) (I S : Measure ℝ) (F : LFibre c H k I S), I univ = ENNReal.ofReal c.ι →
      ∀ G : List (ℕ × ℕ), c.LValid G → ∀ W₁ W₂ : ℝ, 1 ≤ W₁ → W₁ ≤ W₂ →
      ‖prodOp F.T G F.x‖ ^ 2 ≤ W₁⁻¹ →
      ∃ G' : List (ℕ × ℕ), c.LValid G' ∧ ‖prodOp F.T G' F.x‖ ^ 2 ≤ W₂⁻¹ ∧
        (cost G' : ℝ) ≤ cost G + A * ((W₂ / W₁) * (1 + cost G) * Real.log (3 + W₂ + cost G) ^ 11
          + W₂ * (W₂ / W₁) ^ 2 * Real.log (3 + W₂ + cost G) ^ 3
            * Real.sqrt ((1 + cost G) / W₁)) := by
  -- constants
  obtain ⟨ρ, hρ_def⟩ : ∃ ρ : ℝ, ρ = c.ρ := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := hρ_def ▸ c.ρ_pos
  have hρ1 : ρ < 1 := hρ_def ▸ c.ρ_lt_one
  have hAc := c.A_pos
  have hCf := c.Cfr_nonneg
  have hι := c.ι_pos
  obtain ⟨β, hβ⟩ : ∃ β : ℕ, β = ⌈8 * Real.sqrt c.ι⌉₊ + 4 := ⟨_, rfl⟩
  have hβ4 : 4 ≤ β := by rw [hβ]; omega
  have hβι : 16 * Real.sqrt c.ι ≤ 1 + ((β - 1 : ℕ) : ℝ) * 2 := by
    have h1 : 8 * Real.sqrt c.ι ≤ (⌈8 * Real.sqrt c.ι⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((β - 1 : ℕ) : ℝ) = (⌈8 * Real.sqrt c.ι⌉₊ : ℝ) + 3 := by
      rw [hβ]; push_cast [show ⌈8 * Real.sqrt c.ι⌉₊ + 4 - 1 = ⌈8 * Real.sqrt c.ι⌉₊ + 3 by omega]
      ring
    rw [h2]; linarith
  obtain ⟨mρ, hmρ⟩ : ∃ m : ℝ, m = 6 + 32 * c.A := ⟨_, rfl⟩
  have hmρ6 : 6 ≤ mρ := by rw [hmρ]; linarith
  obtain ⟨Lρ, hLρ⟩ : ∃ L : ℝ, L = Real.log (1 / ρ) := ⟨_, rfl⟩
  have hLρpos : 0 < Lρ := by rw [hLρ]; exact Real.log_pos (by rw [lt_div_iff₀ hρ0]; linarith)
  have hCl := c.Cloc_pos
  have hCb := c.Cblk_nonneg
  have hCs := c.Cstar_pos
  have he0 := c.eps0_pos
  obtain ⟨Ar, hAr⟩ : ∃ Ar : ℝ, Ar = 3 + 4 * β * c.Cloc := ⟨_, rfl⟩
  have hAr1 : 1 ≤ Ar := by
    rw [hAr]; have : 0 ≤ 4 * (β : ℝ) * c.Cloc := by positivity
    linarith
  obtain ⟨C₅, hC₅⟩ : ∃ C₅ : ℝ, C₅ = 5 + 64 * c.Cblk * Real.sqrt Ar := ⟨_, rfl⟩
  have hC₅5 : 5 ≤ C₅ := by rw [hC₅]; have := Real.sqrt_nonneg Ar; nlinarith
  obtain ⟨C₆, hC₆⟩ : ∃ C₆ : ℝ, C₆ = 4 * (3 + 2 * mρ / Lρ) := ⟨_, rfl⟩
  have hC₆pos : 0 < C₆ := by rw [hC₆]; positivity
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min c.eps0 (Real.exp (-1)) := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; exact lt_min he0 (Real.exp_pos _)
  obtain ⟨C₇, hC₇⟩ : ∃ C₇ : ℝ, C₇ = max (max (max ((c.Cstar * (C₅ + 2) ^ 2 / m) ^ 2)
      (((C₅ + 2) / c.eps0) ^ 4)) (32 * c.A * c.Cfr + 1)) ((c.s0 : ℝ) ^ 2) := ⟨_, rfl⟩
  have hC₇a : (c.Cstar * (C₅ + 2) ^ 2 / m) ^ 2 ≤ C₇ := by
    rw [hC₇]; exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  have hC₇b : ((C₅ + 2) / c.eps0) ^ 4 ≤ C₇ := by
    rw [hC₇]; exact le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have hC₇c : 32 * c.A * c.Cfr + 1 ≤ C₇ := by
    rw [hC₇]; exact le_max_of_le_left (le_max_right _ _)
  have hC₇d : (c.s0 : ℝ) ^ 2 ≤ C₇ := by rw [hC₇]; exact le_max_right _ _
  have hC₇1 : 1 ≤ C₇ := by have : 0 ≤ 32 * c.A * c.Cfr := by positivity
                           linarith
  have hC₇pos : 0 < C₇ := by linarith
  refine ⟨2 * C₇ * (C₆ + 1) * Ar + 2 * (C₆ + 1) + 2 * C₇ * (C₆ + 1) ^ 2 * Real.sqrt Ar,
    by positivity, ?_⟩
  intro H _ _ _ k I S F hI G hG W₁ W₂ hW₁ hW₁₂ hGx
  have hW₂1 : 1 ≤ W₂ := hW₁.trans hW₁₂
  have hW₁0 : 0 < W₁ := by linarith
  have hW₂0 : 0 < W₂ := by linarith
  obtain ⟨B₁, hB₁⟩ : ∃ B₁ : ℝ, B₁ = (cost G : ℝ) := ⟨_, rfl⟩
  have hB₁0 : 0 ≤ B₁ := by rw [hB₁]; positivity
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = 3 + W₂ + B₁ := ⟨_, rfl⟩
  have hU3 : 3 ≤ U := by rw [hU]; linarith
  have hU0 : 0 < U := by linarith
  have hUW₂ : W₂ ≤ U := by rw [hU]; linarith
  have hUB : 1 + B₁ ≤ U := by rw [hU]; linarith
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = Real.log U := ⟨_, rfl⟩
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le hU0]
    have := Real.exp_one_lt_d9; linarith
  have hℓU : ℓ ≤ U := by rw [hℓ]; have := Real.log_le_sub_one_of_pos hU0; linarith
  have hexpℓ : ∀ a : ℝ, U ^ a = Real.exp (a * ℓ) := fun a => by
    rw [hℓ, Real.rpow_def_of_pos hU0, mul_comm]
  -- localization
  obtain ⟨Υ, hΥ⟩ : ∃ Υ : ℕ, Υ = ⌈U⌉₊ := ⟨_, rfl⟩
  have hΥge : U ≤ Υ := hΥ ▸ Nat.le_ceil _
  have hΥle : (Υ : ℝ) ≤ 2 * U := hΥ ▸ ceil_le_two_mul (by linarith)
  clear hΥ
  have hΥ3 : 3 ≤ Υ := by exact_mod_cast hU3.trans hΥge
  have hcostΥ : cost G ≤ Υ := by
    have : (cost G : ℝ) ≤ Υ := by rw [← hB₁]; linarith
    exact_mod_cast this
  have hsΥ : ∀ p ∈ G, p.1 ≤ Υ := fun p hp => (le_cost_of_mem hG.valid hp).trans hcostΥ
  obtain ⟨R₀, hR₀2, hR₀le, hstep⟩ := F.step hI G hG W₁ hW₁0 hGx β Υ (by omega) hΥ3 hcostΥ hsΥ
  rw [← hρ_def] at hstep
  rw [← hB₁] at hR₀le
  obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = (R₀ : ℝ) + 1 := ⟨_, rfl⟩
  have hR₀2' : (2 : ℝ) ≤ R₀ := by exact_mod_cast hR₀2
  have hr3 : 3 ≤ r := by rw [hr_def]; linarith
  have hlogΥ : Real.log Υ ≤ 2 * ℓ := by
    have h1 : Real.log Υ ≤ Real.log (2 * U) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < Υ)) hΥle
    rw [Real.log_mul (by norm_num) hU0.ne', ← hℓ] at h1
    have : Real.log 2 ≤ ℓ := by
      rw [hℓ]; exact Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hlogΥ0 : 0 ≤ Real.log Υ := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Υ))
  have hr : r ≤ Ar * (1 + B₁) * ℓ ^ 2 := by
    have h1 : c.Cloc * (β : ℝ) * Real.log Υ ^ 2 * (1 + B₁)
        ≤ 4 * β * c.Cloc * (1 + B₁) * ℓ ^ 2 := by
      have h2 : Real.log Υ ^ 2 ≤ (2 * ℓ) ^ 2 := by gcongr
      have h3 : 0 ≤ c.Cloc * (β : ℝ) * (1 + B₁) := by positivity
      calc c.Cloc * (β : ℝ) * Real.log Υ ^ 2 * (1 + B₁)
          = (c.Cloc * (β : ℝ) * (1 + B₁)) * Real.log Υ ^ 2 := by ring
        _ ≤ (c.Cloc * (β : ℝ) * (1 + B₁)) * (2 * ℓ) ^ 2 := by gcongr
        _ = 4 * β * c.Cloc * (1 + B₁) * ℓ ^ 2 := by ring
    have hpos : 0 ≤ 4 * β * c.Cloc * (1 + B₁) * ℓ ^ 2 := by positivity
    have hR : (R₀ : ℝ) ≤ 2 + 4 * β * c.Cloc * (1 + B₁) * ℓ ^ 2 :=
      hR₀le.trans (max_le (by linarith) (by linarith))
    have hone : 1 ≤ (1 + B₁) * ℓ ^ 2 := by
      have : 1 ≤ ℓ ^ 2 := one_le_pow₀ hℓ1
      nlinarith
    rw [hr_def, hAr]
    linarith
  have hsqrtr : Real.sqrt r ≤ Real.sqrt Ar * Real.sqrt (1 + B₁) * ℓ := by
    rw [← Real.sqrt_mul (by linarith), ← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ ℓ),
      ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hr
  -- J
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = ⌈C₅ * ℓ⌉₊ := ⟨_, rfl⟩
  have hJge : C₅ * ℓ ≤ J := hJ ▸ Nat.le_ceil _
  have hJle : (J : ℝ) ≤ C₅ * ℓ + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ C₅ * ℓ by positivity); rw [hJ]; linarith
  clear hJ
  have hJ2 : 2 ≤ J := by
    have : (2 : ℝ) ≤ J := by nlinarith
    exact_mod_cast this
  have hJ1 : (J : ℝ) + 1 ≤ (C₅ + 2) * ℓ := by nlinarith
  -- N
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈C₆ * (W₂ / W₁) * ℓ⌉₊ := ⟨_, rfl⟩
  have hρW : 1 ≤ W₂ / W₁ := by rw [le_div_iff₀ hW₁0]; linarith
  have hNge : C₆ * (W₂ / W₁) * ℓ ≤ N := hN ▸ Nat.le_ceil _
  have hNle : (N : ℝ) ≤ (C₆ + 1) * (W₂ / W₁) * ℓ := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ C₆ * (W₂ / W₁) * ℓ by positivity)
    have h2 : 1 ≤ (W₂ / W₁) * ℓ := one_le_mul_of_one_le_of_one_le hρW hℓ1
    rw [← hN] at h1
    linarith
  clear hN
  have hN1 : 1 ≤ N := by
    have h2 : 1 ≤ (W₂ / W₁) * ℓ := one_le_mul_of_one_le_of_one_le hρW hℓ1
    have h12 : 0 ≤ 2 * mρ / Lρ := by have : 0 ≤ mρ := by linarith
                                     positivity
    have hC6 : 1 ≤ C₆ := by rw [hC₆]; linarith
    have h3 : 1 ≤ C₆ * (W₂ / W₁) * ℓ := by
      rw [mul_assoc]; exact one_le_mul_of_one_le_of_one_le hC6 h2
    have : (1 : ℝ) ≤ N := le_trans h3 hNge
    exact_mod_cast this
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  -- s
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = C₇ * (r * ℓ ^ 8 + W₂ * N * Real.sqrt (r / W₁)) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hQ1 : C₇ * r * ℓ ^ 8 ≤ Q := by
    rw [hQ]; have : 0 ≤ W₂ * N * Real.sqrt (r / W₁) := by positivity
    nlinarith
  have hQ2 : C₇ * (W₂ * N * Real.sqrt (r / W₁)) ≤ Q := by
    rw [hQ]; have : 0 ≤ r * ℓ ^ 8 := by positivity
    nlinarith
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = ⌈Real.sqrt Q⌉₊ := ⟨_, rfl⟩
  have hsge : Real.sqrt Q ≤ s := hs ▸ Nat.le_ceil _
  have hsle : (s : ℝ) ≤ Real.sqrt Q + 1 := by
    have := Nat.ceil_lt_add_one (Real.sqrt_nonneg Q); rw [hs]; linarith
  clear hs
  have hs2ge : Q ≤ (s : ℝ) ^ 2 := by
    have := Real.sq_sqrt hQ0
    nlinarith [Real.sqrt_nonneg Q]
  have hQge1 : 1 ≤ Q := by
    have : 1 ≤ C₇ * r * ℓ ^ 8 := by
      have h8 : 1 ≤ ℓ ^ 8 := one_le_pow₀ hℓ1
      have hr1 : 1 ≤ r := by linarith
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC₇1 hr1) h8
    linarith
  have hs1 : 1 ≤ s := by
    have : (1 : ℝ) ≤ s := le_trans (by rw [Real.one_le_sqrt]; linarith) hsge
    exact_mod_cast this
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  have hss0 : c.s0 ≤ s := by
    have h1 : C₇ ≤ Q := by
      have h8 : 1 ≤ ℓ ^ 8 := one_le_pow₀ hℓ1
      have hr1 : 1 ≤ r := by linarith
      have : C₇ ≤ C₇ * r * ℓ ^ 8 := by
        have : 1 ≤ r * ℓ ^ 8 := one_le_mul_of_one_le_of_one_le hr1 h8
        nlinarith
      linarith
    have h2 : (c.s0 : ℝ) ≤ Real.sqrt Q := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg c.s0)]
      exact Real.sqrt_le_sqrt (hC₇d.trans h1)
    exact_mod_cast h2.trans hsge
  have hsl4 : Real.sqrt C₇ * Real.sqrt r * ℓ ^ 4 ≤ s := by
    refine le_trans ?_ hsge
    rw [← Real.sqrt_mul hC₇pos.le, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ℓ ^ 4),
      ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    calc C₇ * r * (ℓ ^ 4) ^ 2 = C₇ * r * ℓ ^ 8 := by ring
      _ ≤ Q := hQ1
  -- n₀
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, n₀ = ⌈mρ * Real.log U / Real.log (1 / ρ)⌉₊ := ⟨_, rfl⟩
  have hρn₀ : ρ ^ n₀ ≤ U ^ (-mρ) := hn₀ ▸ rho_pow_ceil_le hρ0 hρ1 (by linarith)
  have hn₀le : (n₀ : ℝ) ≤ mρ * ℓ / Lρ + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ mρ * Real.log U / Real.log (1 / ρ) by
      rw [← hLρ]; have : 0 ≤ Real.log U := by linarith [hℓ ▸ hℓ1]
      have : 0 ≤ mρ := by linarith
      positivity)
    rw [hn₀, ← hℓ, ← hLρ] at *; linarith
  clear hn₀
  -- block hypotheses
  have hJ32 : ((J : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤ ((C₅ + 2) * ℓ) ^ 2 := by
    have h1 : ((J : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤ ((J : ℝ) + 1) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_two] at h1
    exact h1.trans (by gcongr)
  have hlam : c.lam R₀ s J ≤ m := by
    unfold LConsts.lam
    rw [← hr_def, div_le_iff₀ hs0]
    have hC₇s : c.Cstar * (C₅ + 2) ^ 2 ≤ m * Real.sqrt C₇ := by
      have := Real.sqrt_le_sqrt hC₇a
      rw [Real.sqrt_sq (by positivity)] at this
      rw [div_le_iff₀ hm0] at this; linarith
    have hl24 : ℓ ^ 2 ≤ ℓ ^ 4 := pow_le_pow_right₀ hℓ1 (by norm_num)
    have hsr0 := Real.sqrt_nonneg r
    calc c.Cstar * ((J : ℝ) + 1) ^ ((3 : ℝ) / 2) * Real.sqrt r
        ≤ c.Cstar * ((C₅ + 2) * ℓ) ^ 2 * Real.sqrt r :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ32 hCs.le) hsr0
      _ = c.Cstar * (C₅ + 2) ^ 2 * (Real.sqrt r * ℓ ^ 2) := by ring
      _ ≤ m * Real.sqrt C₇ * (Real.sqrt r * ℓ ^ 4) :=
          mul_le_mul hC₇s (mul_le_mul_of_nonneg_left hl24 hsr0) (by positivity) (by positivity)
      _ = m * (Real.sqrt C₇ * Real.sqrt r * ℓ ^ 4) := by ring
      _ ≤ m * s := mul_le_mul_of_nonneg_left hsl4 hm0.le
  have hlam_eps : c.lam R₀ s J ≤ c.eps0 := hlam.trans (by rw [hm]; exact min_le_left _ _)
  have hlam_e : c.lam R₀ s J ≤ Real.exp (-1) := hlam.trans (by rw [hm]; exact min_le_right _ _)
  have hJeps : ((J : ℝ) + 1) / Real.sqrt ((s : ℝ) + 1) ≤ c.eps0 := by
    have hsq : 0 < Real.sqrt ((s : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
    rw [div_le_iff₀ hsq]
    have h7 : ((C₅ + 2) / c.eps0) ^ 2 ≤ Real.sqrt C₇ := by
      have := Real.sqrt_le_sqrt hC₇b
      rwa [show ((C₅ + 2) / c.eps0) ^ 4 = (((C₅ + 2) / c.eps0) ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)] at this
    have hl24 : ℓ ^ 2 ≤ ℓ ^ 4 := pow_le_pow_right₀ hℓ1 (by norm_num)
    have hsr1 : 1 ≤ Real.sqrt r := by rw [Real.one_le_sqrt]; linarith
    have hsbig : ((C₅ + 2) / c.eps0) ^ 2 * ℓ ^ 2 ≤ s := by
      calc ((C₅ + 2) / c.eps0) ^ 2 * ℓ ^ 2 ≤ Real.sqrt C₇ * 1 * ℓ ^ 4 := by
            rw [mul_one]; exact mul_le_mul h7 hl24 (by positivity) (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt C₇ * Real.sqrt r * ℓ ^ 4 := by
            gcongr
        _ ≤ s := hsl4
    have hle : (C₅ + 2) * ℓ / c.eps0 ≤ Real.sqrt ((s : ℝ) + 1) := by
      apply Real.le_sqrt_of_sq_le
      calc ((C₅ + 2) * ℓ / c.eps0) ^ 2 = ((C₅ + 2) / c.eps0) ^ 2 * ℓ ^ 2 := by ring
        _ ≤ (s : ℝ) := hsbig
        _ ≤ (s : ℝ) + 1 := by linarith
    calc (J : ℝ) + 1 ≤ (C₅ + 2) * ℓ := hJ1
      _ = c.eps0 * ((C₅ + 2) * ℓ / c.eps0) := by field_simp
      _ ≤ c.eps0 * Real.sqrt ((s : ℝ) + 1) := mul_le_mul_of_nonneg_left hle he0.le
  have hmain := hstep s J N n₀ hss0 hJ2 hlam_eps hJeps hN1
  rw [← hr_def] at hmain
  -- bounds on the pieces
  have hε : ((Υ : ℝ) ^ β)⁻¹ ≤ (U ^ β)⁻¹ := inv_anti₀ (by positivity) (by gcongr)
  have hε0 : 0 ≤ ((Υ : ℝ) ^ β)⁻¹ := by positivity
  have hU27 : (27 : ℝ) ≤ U ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hU3 3; norm_num at this; exact this
  have hU243 : (243 : ℝ) ≤ U ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hU3 5; norm_num at this; exact this
  have hU4 : 27 * W₂ ≤ U ^ 4 := by
    calc 27 * W₂ ≤ 27 * U := by linarith
      _ ≤ U ^ 3 * U := mul_le_mul_of_nonneg_right hU27 (by linarith)
      _ = U ^ 4 := by ring
  have hU6 : 243 * W₂ ≤ U ^ 6 := by
    calc 243 * W₂ ≤ 243 * U := by linarith
      _ ≤ U ^ 5 * U := mul_le_mul_of_nonneg_right hU243 (by linarith)
      _ = U ^ 6 := by ring
  have hsqW : Real.sqrt W₁⁻¹ ≤ 1 := by
    rw [Real.sqrt_le_one]; exact inv_le_one_of_one_le₀ hW₁
  have hsqW' : Real.sqrt W₁⁻¹ = (Real.sqrt W₁)⁻¹ := Real.sqrt_inv W₁
  have hW₂inv0 : 0 ≤ W₂⁻¹ := by positivity
  have hsqrt2le : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hUβ : U ≤ U ^ β := by
    calc U = U ^ 1 := (pow_one U).symm
      _ ≤ U ^ β := pow_le_pow_right₀ (by linarith) (by omega)
  have hpref : Real.sqrt W₁⁻¹ + ((Υ : ℝ) ^ β)⁻¹ ≤ 2 * Real.sqrt W₁⁻¹ := by
    have hUU : W₁ ≤ U ^ β := by linarith
    have h1 : (U ^ β)⁻¹ ≤ W₁⁻¹ := inv_anti₀ hW₁0 hUU
    have h0 : 0 ≤ W₁⁻¹ := by positivity
    have h3 : W₁⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hW₁
    have h2 : W₁⁻¹ ≤ Real.sqrt W₁⁻¹ :=
      Real.le_sqrt_of_sq_le (pow_le_of_le_one h0 h3 (by norm_num))
    linarith
  have hT1 : (1 + 2 * (n₀ : ℝ)) / (N * W₁) ≤ (1 / 4) * W₂⁻¹ := by
    rw [div_le_iff₀ (by positivity)]
    have e6 : mρ * ℓ / Lρ = mρ / Lρ * ℓ := by ring
    have h1 : 1 + 2 * (n₀ : ℝ) ≤ (3 + 2 * mρ / Lρ) * ℓ := by
      have e : (3 + 2 * mρ / Lρ) * ℓ = 3 * ℓ + 2 * (mρ / Lρ * ℓ) := by ring
      rw [e]; rw [e6] at hn₀le; linarith
    have h2 : C₆ * W₂ * ℓ ≤ N * W₁ := by
      have := mul_le_mul_of_nonneg_right hNge hW₁0.le
      have e : C₆ * (W₂ / W₁) * ℓ * W₁ = C₆ * W₂ * ℓ := by
        rw [show C₆ * (W₂ / W₁) * ℓ * W₁ = C₆ * ℓ * (W₂ / W₁ * W₁) by ring,
          div_mul_cancel₀ W₂ hW₁0.ne']; ring
      rwa [e] at this
    have e2 : (3 + 2 * mρ / Lρ) * ℓ = (1 / 4) * W₂⁻¹ * (C₆ * W₂ * ℓ) := by
      rw [hC₆, show (1 / 4) * W₂⁻¹ * (4 * (3 + 2 * mρ / Lρ) * W₂ * ℓ)
        = (3 + 2 * mρ / Lρ) * ℓ * (W₂⁻¹ * W₂) by ring, inv_mul_cancel₀ hW₂0.ne', mul_one]
    calc 1 + 2 * (n₀ : ℝ) ≤ (3 + 2 * mρ / Lρ) * ℓ := h1
      _ = (1 / 4) * W₂⁻¹ * (C₆ * W₂ * ℓ) := e2
      _ ≤ (1 / 4) * W₂⁻¹ * (N * W₁) := by gcongr
  have hT2 : 2 * (Real.sqrt c.ι * ((Υ : ℝ) ^ β)⁻¹) ≤ (1 / 8) * W₂⁻¹ := by
    have hUβ' : 16 * Real.sqrt c.ι * W₂ ≤ U ^ β := by
      have h3 : (3 : ℝ) ^ (β - 1) ≤ U ^ (β - 1) := pow_le_pow_left₀ (by norm_num) hU3 _
      have hb : 1 + ((β - 1 : ℕ) : ℝ) * 2 ≤ (1 + 2 : ℝ) ^ (β - 1) :=
        one_add_mul_le_pow (by norm_num) _
      norm_num at hb
      have hUe : U ^ β = U * U ^ (β - 1) := by
        rw [← pow_succ']; congr 1; omega
      have hsι := Real.sqrt_nonneg c.ι
      rw [hUe]
      calc 16 * Real.sqrt c.ι * W₂ = W₂ * (16 * Real.sqrt c.ι) := by ring
        _ ≤ U * U ^ (β - 1) := by
          apply mul_le_mul hUW₂ _ (by positivity) (by linarith)
          push_cast at hβι
          linarith
    have h0 : 0 < Real.sqrt c.ι := Real.sqrt_pos.mpr hι
    have h1 : ((Υ : ℝ) ^ β)⁻¹ ≤ (16 * Real.sqrt c.ι * W₂)⁻¹ :=
      hε.trans (inv_anti₀ (by positivity) hUβ')
    have : Real.sqrt c.ι * ((Υ : ℝ) ^ β)⁻¹ ≤ Real.sqrt c.ι * (16 * Real.sqrt c.ι * W₂)⁻¹ :=
      mul_le_mul_of_nonneg_left h1 h0.le
    have e : Real.sqrt c.ι * (16 * Real.sqrt c.ι * W₂)⁻¹ = (1 / 16) * W₂⁻¹ := by
      field_simp
    linarith
  -- the bracket, multiplied by 2 (√W₁⁻¹ + ε)
  have hl0 := c.lam_nonneg R₀ s J
  have hsr0 : 0 < Real.sqrt r := Real.sqrt_pos.mpr (by linarith)
  have hsW0 : 0 < Real.sqrt W₁ := Real.sqrt_pos.mpr hW₁0
  -- term 3
  have h3 : 4 * Real.sqrt W₁⁻¹ * (c.A * ρ ^ n₀) ≤ (1 / 8) * W₂⁻¹ := by
    have hUm : 32 * c.A * W₂ ≤ U ^ mρ := by
      have h1 : U ^ mρ = U * U ^ (5 + 32 * c.A) := by
        rw [hmρ, show 6 + 32 * c.A = 1 + (5 + 32 * c.A) by ring, Real.rpow_add hU0,
          Real.rpow_one]
      have h2 : 32 * c.A ≤ U ^ (5 + 32 * c.A) := by
        rw [hexpℓ]
        have := Real.add_one_le_exp ((5 + 32 * c.A) * ℓ)
        have : 5 + 32 * c.A ≤ (5 + 32 * c.A) * ℓ := le_mul_of_one_le_right (by positivity) hℓ1
        linarith
      rw [h1]
      calc 32 * c.A * W₂ = W₂ * (32 * c.A) := by ring
        _ ≤ U * U ^ (5 + 32 * c.A) := mul_le_mul hUW₂ h2 (by positivity) (by linarith)
    have hρ6 : ρ ^ n₀ ≤ (32 * c.A * W₂)⁻¹ := by
      refine hρn₀.trans ?_
      rw [Real.rpow_neg hU0.le]
      exact inv_anti₀ (by positivity) hUm
    have hρn0 : 0 ≤ ρ ^ n₀ := by positivity
    have hB : Real.sqrt W₁⁻¹ * (c.A * ρ ^ n₀) ≤ 1 * (c.A * ρ ^ n₀) :=
      mul_le_mul_of_nonneg_right hsqW (by positivity)
    have hC : c.A * ρ ^ n₀ ≤ c.A * (32 * c.A * W₂)⁻¹ := mul_le_mul_of_nonneg_left hρ6 hAc.le
    have e : c.A * (32 * c.A * W₂)⁻¹ = (1 / 32) * W₂⁻¹ := by field_simp
    have e2 : 4 * Real.sqrt W₁⁻¹ * (c.A * ρ ^ n₀) = 4 * (Real.sqrt W₁⁻¹ * (c.A * ρ ^ n₀)) := by
      ring
    rw [e2]; linarith
  -- term 4
  have h4 : 4 * Real.sqrt W₁⁻¹ * (c.Cblk * Real.sqrt r * c.lam R₀ s J ^ ((J : ℝ) / 2))
      ≤ (1 / 8) * W₂⁻¹ := by
    have hpow : c.lam R₀ s J ^ ((J : ℝ) / 2) ≤ U ^ (-(C₅ / 2)) := by
      have hJℓ : -((J : ℝ) / 2) ≤ -(C₅ / 2) * ℓ := by linarith
      calc c.lam R₀ s J ^ ((J : ℝ) / 2) ≤ Real.exp (-1) ^ ((J : ℝ) / 2) :=
            Real.rpow_le_rpow hl0 hlam_e (by positivity)
        _ = Real.exp (-((J : ℝ) / 2)) := by rw [← Real.exp_mul]; ring_nf
        _ ≤ Real.exp (-(C₅ / 2) * ℓ) := Real.exp_le_exp.mpr hJℓ
        _ = U ^ (-(C₅ / 2)) := (hexpℓ _).symm
    have hsr' : Real.sqrt r ≤ Real.sqrt Ar * U ^ ((3 : ℝ) / 2) := by
      refine hsqrtr.trans ?_
      have h1 : Real.sqrt (1 + B₁) ≤ U ^ ((1 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow (by linarith) hUB (by norm_num)
      have h2 : U ^ ((3 : ℝ) / 2) = U ^ ((1 : ℝ) / 2) * U := by
        rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.rpow_add hU0, Real.rpow_one]
      rw [h2, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul h1 hℓU (by linarith) (by positivity)) (Real.sqrt_nonneg _)
    have hbig : 32 * c.Cblk * Real.sqrt Ar ≤ U ^ ((C₅ - 5) / 2) := by
      rw [hexpℓ]
      have h1 := Real.add_one_le_exp ((C₅ - 5) / 2 * ℓ)
      have h2 : (C₅ - 5) / 2 ≤ (C₅ - 5) / 2 * ℓ := le_mul_of_one_le_right (by linarith) hℓ1
      have h3 : (C₅ - 5) / 2 = 32 * c.Cblk * Real.sqrt Ar := by rw [hC₅]; ring
      linarith
    have hX0 : 0 ≤ Real.sqrt r * c.lam R₀ s J ^ ((J : ℝ) / 2) := by positivity
    have hkey : Real.sqrt r * c.lam R₀ s J ^ ((J : ℝ) / 2) * U ^ ((C₅ - 5) / 2)
        ≤ Real.sqrt Ar * U⁻¹ := by
      calc Real.sqrt r * c.lam R₀ s J ^ ((J : ℝ) / 2) * U ^ ((C₅ - 5) / 2)
          ≤ (Real.sqrt Ar * U ^ ((3 : ℝ) / 2)) * U ^ (-(C₅ / 2)) * U ^ ((C₅ - 5) / 2) := by
            gcongr
        _ = Real.sqrt Ar * U ^ ((3 : ℝ) / 2 + -(C₅ / 2) + (C₅ - 5) / 2) := by
            rw [Real.rpow_add hU0, Real.rpow_add hU0]; ring
        _ = Real.sqrt Ar * U⁻¹ := by
            rw [show (3 : ℝ) / 2 + -(C₅ / 2) + (C₅ - 5) / 2 = -1 by ring, Real.rpow_neg_one]
    have hUinv : U⁻¹ ≤ W₂⁻¹ := inv_anti₀ hW₂0 hUW₂
    have hAr0 : 0 < Real.sqrt Ar := Real.sqrt_pos.mpr (by linarith)
    -- Cblk X · 32 √Ar ≤ X · U^{(C₅-5)/2} ≤ √Ar U⁻¹ ≤ √Ar W₂⁻¹
    have h5 : (c.Cblk * (Real.sqrt r * c.lam R₀ s J ^ ((J : ℝ) / 2)) * 32) * Real.sqrt Ar
        ≤ W₂⁻¹ * Real.sqrt Ar := by
      have hm1 : (c.Cblk * (Real.sqrt r * c.lam R₀ s J ^ ((J : ℝ) / 2)) * 32) * Real.sqrt Ar
          = (Real.sqrt r * c.lam R₀ s J ^ ((J : ℝ) / 2)) * (32 * c.Cblk * Real.sqrt Ar) := by ring
      rw [hm1]
      calc (Real.sqrt r * c.lam R₀ s J ^ ((J : ℝ) / 2)) * (32 * c.Cblk * Real.sqrt Ar)
          ≤ (Real.sqrt r * c.lam R₀ s J ^ ((J : ℝ) / 2)) * U ^ ((C₅ - 5) / 2) :=
            mul_le_mul_of_nonneg_left hbig hX0
        _ ≤ Real.sqrt Ar * U⁻¹ := hkey
        _ ≤ Real.sqrt Ar * W₂⁻¹ := mul_le_mul_of_nonneg_left hUinv hAr0.le
        _ = W₂⁻¹ * Real.sqrt Ar := by ring
    have hA' : c.Cblk * (Real.sqrt r * c.lam R₀ s J ^ ((J : ℝ) / 2)) * 32 ≤ W₂⁻¹ :=
      le_of_mul_le_mul_right h5 hAr0
    have h0 : 0 ≤ c.Cblk * (Real.sqrt r * c.lam R₀ s J ^ ((J : ℝ) / 2)) := by positivity
    have hB : Real.sqrt W₁⁻¹ * (c.Cblk * (Real.sqrt r * c.lam R₀ s J ^ ((J : ℝ) / 2)))
        ≤ 1 * (c.Cblk * (Real.sqrt r * c.lam R₀ s J ^ ((J : ℝ) / 2))) :=
      mul_le_mul_of_nonneg_right hsqW h0
    have e : 4 * Real.sqrt W₁⁻¹ * (c.Cblk * Real.sqrt r * c.lam R₀ s J ^ ((J : ℝ) / 2))
        = 4 * (Real.sqrt W₁⁻¹ * (c.Cblk * (Real.sqrt r * c.lam R₀ s J ^ ((J : ℝ) / 2)))) := by
      ring
    rw [e]; linarith
  -- term 5
  have h5 : 4 * Real.sqrt W₁⁻¹ * (c.A * Real.sqrt R₀ * (c.Cfr * N / (s : ℝ) ^ 2))
      ≤ (1 / 8) * W₂⁻¹ := by
    have hR : Real.sqrt R₀ ≤ Real.sqrt r := by
      apply Real.sqrt_le_sqrt; rw [hr_def]; linarith
    have hsq2 : C₇ * W₂ * N * (Real.sqrt r / Real.sqrt W₁) ≤ (s : ℝ) ^ 2 := by
      refine le_trans (le_of_eq ?_) (hQ2.trans hs2ge)
      rw [Real.sqrt_div (by linarith)]; ring
    have hden : 0 < C₇ * W₂ * Real.sqrt r := by positivity
    have hfrac : c.Cfr * N / (s : ℝ) ^ 2 ≤ c.Cfr * Real.sqrt W₁ / (C₇ * W₂ * Real.sqrt r) := by
      rw [div_le_div_iff₀ (by positivity) hden]
      have h1 := mul_le_mul_of_nonneg_left hsq2
        (show (0 : ℝ) ≤ c.Cfr * Real.sqrt W₁ by positivity)
      have e : c.Cfr * Real.sqrt W₁ * (C₇ * W₂ * N * (Real.sqrt r / Real.sqrt W₁))
          = c.Cfr * N * (C₇ * W₂ * Real.sqrt r) := by
        rw [show c.Cfr * Real.sqrt W₁ * (C₇ * W₂ * N * (Real.sqrt r / Real.sqrt W₁))
          = c.Cfr * N * (C₇ * W₂ * Real.sqrt r) * (Real.sqrt W₁ / Real.sqrt W₁) by ring,
          div_self hsW0.ne', mul_one]
      linarith
    have hval : 4 * (Real.sqrt W₁)⁻¹ * (c.A * Real.sqrt r
          * (c.Cfr * Real.sqrt W₁ / (C₇ * W₂ * Real.sqrt r))) = 4 * c.A * c.Cfr / C₇ * W₂⁻¹ := by
      field_simp
    have hC7' : 4 * c.A * c.Cfr / C₇ ≤ 1 / 8 := by
      rw [div_le_iff₀ hC₇pos]; linarith
    calc 4 * Real.sqrt W₁⁻¹ * (c.A * Real.sqrt R₀ * (c.Cfr * N / (s : ℝ) ^ 2))
        ≤ 4 * (Real.sqrt W₁)⁻¹ * (c.A * Real.sqrt r
            * (c.Cfr * Real.sqrt W₁ / (C₇ * W₂ * Real.sqrt r))) := by
          rw [hsqW']; gcongr
      _ = 4 * c.A * c.Cfr / C₇ * W₂⁻¹ := hval
      _ ≤ (1 / 8) * W₂⁻¹ := mul_le_mul_of_nonneg_right hC7' hW₂inv0
  have hbr0 : 0 ≤ c.A * ρ ^ n₀
      + c.Cblk * Real.sqrt r * c.lam R₀ s J ^ ((J : ℝ) / 2)
      + c.A * Real.sqrt R₀ * (c.Cfr * N / (s : ℝ) ^ 2) := by positivity
  have hT345 : 2 * (Real.sqrt W₁⁻¹ + ((Υ : ℝ) ^ β)⁻¹) * (c.A * ρ ^ n₀
        + c.Cblk * Real.sqrt r * c.lam R₀ s J ^ ((J : ℝ) / 2)
        + c.A * Real.sqrt R₀ * (c.Cfr * N / (s : ℝ) ^ 2)) ≤ (3 / 8) * W₂⁻¹ := by
    have hm := mul_le_mul_of_nonneg_right hpref hbr0
    have e : 2 * (2 * Real.sqrt W₁⁻¹) * (c.A * ρ ^ n₀
          + c.Cblk * Real.sqrt r * c.lam R₀ s J ^ ((J : ℝ) / 2)
          + c.A * Real.sqrt R₀ * (c.Cfr * N / (s : ℝ) ^ 2))
        = 4 * Real.sqrt W₁⁻¹ * (c.A * ρ ^ n₀)
          + 4 * Real.sqrt W₁⁻¹ * (c.Cblk * Real.sqrt r * c.lam R₀ s J ^ ((J : ℝ) / 2))
          + 4 * Real.sqrt W₁⁻¹ * (c.A * Real.sqrt R₀ * (c.Cfr * N / (s : ℝ) ^ 2)) := by ring
    have e2 : 2 * (Real.sqrt W₁⁻¹ + ((Υ : ℝ) ^ β)⁻¹) * (c.A * ρ ^ n₀
          + c.Cblk * Real.sqrt r * c.lam R₀ s J ^ ((J : ℝ) / 2)
          + c.A * Real.sqrt R₀ * (c.Cfr * N / (s : ℝ) ^ 2))
        = 2 * ((Real.sqrt W₁⁻¹ + ((Υ : ℝ) ^ β)⁻¹) * (c.A * ρ ^ n₀
          + c.Cblk * Real.sqrt r * c.lam R₀ s J ^ ((J : ℝ) / 2)
          + c.A * Real.sqrt R₀ * (c.Cfr * N / (s : ℝ) ^ 2))) := by ring
    have e3 : 2 * (2 * Real.sqrt W₁⁻¹) * (c.A * ρ ^ n₀
          + c.Cblk * Real.sqrt r * c.lam R₀ s J ^ ((J : ℝ) / 2)
          + c.A * Real.sqrt R₀ * (c.Cfr * N / (s : ℝ) ^ 2))
        = 2 * (2 * Real.sqrt W₁⁻¹ * (c.A * ρ ^ n₀
          + c.Cblk * Real.sqrt r * c.lam R₀ s J ^ ((J : ℝ) / 2)
          + c.A * Real.sqrt R₀ * (c.Cfr * N / (s : ℝ) ^ 2))) := by ring
    linarith
  refine ⟨(s, N) :: G, LConsts.LValid.cons hss0 hN1 hG, ?_, ?_⟩
  · refine hmain.trans ?_
    have e : 2 * (Real.sqrt c.ι * ((Υ : ℝ) ^ β)⁻¹ + (Real.sqrt W₁⁻¹ + ((Υ : ℝ) ^ β)⁻¹) *
          (c.A * ρ ^ n₀ + c.Cblk * Real.sqrt r * c.lam R₀ s J ^ ((J : ℝ) / 2)
            + c.A * Real.sqrt R₀ * (c.Cfr * N / (s : ℝ) ^ 2)))
        = 2 * (Real.sqrt c.ι * ((Υ : ℝ) ^ β)⁻¹) + 2 * (Real.sqrt W₁⁻¹ + ((Υ : ℝ) ^ β)⁻¹) *
          (c.A * ρ ^ n₀ + c.Cblk * Real.sqrt r * c.lam R₀ s J ^ ((J : ℝ) / 2)
            + c.A * Real.sqrt R₀ * (c.Cfr * N / (s : ℝ) ^ 2)) := by ring
    rw [e]
    linarith
  · rw [cost_cons, ← hB₁, ← hU, ← hℓ]
    push_cast
    have hs2le : (s : ℝ) ^ 2 ≤ 2 * Q + 2 := by
      have h1 := Real.sq_sqrt hQ0
      have h2 : (s : ℝ) ^ 2 ≤ (Real.sqrt Q + 1) ^ 2 := by gcongr
      have h3 : (Real.sqrt Q + 1) ^ 2 ≤ 2 * (Real.sqrt Q) ^ 2 + 2 := by
        nlinarith [sq_nonneg (Real.sqrt Q - 1)]
      linarith
    have hrW : Real.sqrt (r / W₁) ≤ Real.sqrt Ar * ℓ * Real.sqrt ((1 + B₁) / W₁) := by
      rw [Real.sqrt_div (by linarith), Real.sqrt_div (by linarith),
        div_le_iff₀ hsW0]
      calc Real.sqrt r ≤ Real.sqrt Ar * Real.sqrt (1 + B₁) * ℓ := hsqrtr
        _ = Real.sqrt Ar * ℓ * (Real.sqrt (1 + B₁) / Real.sqrt W₁) * Real.sqrt W₁ := by
            rw [show Real.sqrt Ar * ℓ * (Real.sqrt (1 + B₁) / Real.sqrt W₁) * Real.sqrt W₁
              = Real.sqrt Ar * Real.sqrt (1 + B₁) * ℓ * (Real.sqrt W₁ / Real.sqrt W₁) by ring,
              div_self hsW0.ne', mul_one]
    have hNs : (N : ℝ) * (s : ℝ) ^ 2 ≤ 2 * C₇ * (N * r * ℓ ^ 8)
        + 2 * C₇ * (W₂ * N ^ 2 * Real.sqrt (r / W₁)) + 2 * N := by
      calc (N : ℝ) * (s : ℝ) ^ 2 ≤ N * (2 * Q + 2) := mul_le_mul_of_nonneg_left hs2le hN0.le
        _ = _ := by rw [hQ]; ring
    have hX1 : (N : ℝ) * r * ℓ ^ 8 ≤ (C₆ + 1) * Ar * ((W₂ / W₁) * (1 + B₁) * ℓ ^ 11) := by
      calc (N : ℝ) * r * ℓ ^ 8
          ≤ ((C₆ + 1) * (W₂ / W₁) * ℓ) * (Ar * (1 + B₁) * ℓ ^ 2) * ℓ ^ 8 := by
            gcongr
        _ = _ := by ring
    have hX2 : W₂ * (N : ℝ) ^ 2 * Real.sqrt (r / W₁) ≤ (C₆ + 1) ^ 2 * Real.sqrt Ar
        * (W₂ * (W₂ / W₁) ^ 2 * ℓ ^ 3 * Real.sqrt ((1 + B₁) / W₁)) := by
      calc W₂ * (N : ℝ) ^ 2 * Real.sqrt (r / W₁)
          ≤ W₂ * ((C₆ + 1) * (W₂ / W₁) * ℓ) ^ 2
            * (Real.sqrt Ar * ℓ * Real.sqrt ((1 + B₁) / W₁)) := by
            gcongr
        _ = _ := by ring
    have hX3 : (N : ℝ) ≤ (C₆ + 1) * ((W₂ / W₁) * (1 + B₁) * ℓ ^ 11) := by
      refine hNle.trans ?_
      have h1 : ℓ ≤ ℓ ^ 11 := by
        calc ℓ = ℓ ^ 1 := (pow_one ℓ).symm
          _ ≤ ℓ ^ 11 := pow_le_pow_right₀ hℓ1 (by norm_num)
      have h2 : ℓ ≤ (1 + B₁) * ℓ ^ 11 :=
        h1.trans (le_mul_of_one_le_left (by positivity) (by linarith))
      have h3 := mul_le_mul_of_nonneg_left h2
        (show (0 : ℝ) ≤ (C₆ + 1) * (W₂ / W₁) by positivity)
      calc (C₆ + 1) * (W₂ / W₁) * ℓ ≤ (C₆ + 1) * (W₂ / W₁) * ((1 + B₁) * ℓ ^ 11) := h3
        _ = _ := by ring
    have hm1 := mul_le_mul_of_nonneg_left hX1 (show (0 : ℝ) ≤ 2 * C₇ by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hX2 (show (0 : ℝ) ≤ 2 * C₇ by positivity)
    have hm3 := mul_le_mul_of_nonneg_left hX3 (show (0 : ℝ) ≤ 2 by norm_num)
    have e : (2 * C₇ * (C₆ + 1) * Ar + 2 * (C₆ + 1) + 2 * C₇ * (C₆ + 1) ^ 2 * Real.sqrt Ar)
        * ((W₂ / W₁) * (1 + B₁) * ℓ ^ 11
          + W₂ * (W₂ / W₁) ^ 2 * ℓ ^ 3 * Real.sqrt ((1 + B₁) / W₁))
        = 2 * C₇ * ((C₆ + 1) * Ar * ((W₂ / W₁) * (1 + B₁) * ℓ ^ 11))
          + 2 * C₇ * ((C₆ + 1) ^ 2 * Real.sqrt Ar
            * (W₂ * (W₂ / W₁) ^ 2 * ℓ ^ 3 * Real.sqrt ((1 + B₁) / W₁)))
          + 2 * ((C₆ + 1) * ((W₂ / W₁) * (1 + B₁) * ℓ ^ 11))
          + (2 * C₇ * (C₆ + 1) * Ar + 2 * C₇ * (C₆ + 1) ^ 2 * Real.sqrt Ar)
            * ((W₂ / W₁) * (1 + B₁) * ℓ ^ 11) * 0
          + 2 * (C₆ + 1) * (W₂ * (W₂ / W₁) ^ 2 * ℓ ^ 3 * Real.sqrt ((1 + B₁) / W₁))
          + 2 * C₇ * (C₆ + 1) * Ar * (W₂ * (W₂ / W₁) ^ 2 * ℓ ^ 3 * Real.sqrt ((1 + B₁) / W₁))
          + 2 * C₇ * (C₆ + 1) ^ 2 * Real.sqrt Ar * ((W₂ / W₁) * (1 + B₁) * ℓ ^ 11) := by ring
    have hY1 : 0 ≤ (W₂ / W₁) * (1 + B₁) * ℓ ^ 11 := by positivity
    have hY2 : 0 ≤ W₂ * (W₂ / W₁) ^ 2 * ℓ ^ 3 * Real.sqrt ((1 + B₁) / W₁) := by positivity
    have hZ1 : 0 ≤ 2 * (C₆ + 1) * (W₂ * (W₂ / W₁) ^ 2 * ℓ ^ 3 * Real.sqrt ((1 + B₁) / W₁)) := by
      positivity
    have hZ2 : 0 ≤ 2 * C₇ * (C₆ + 1) * Ar
        * (W₂ * (W₂ / W₁) ^ 2 * ℓ ^ 3 * Real.sqrt ((1 + B₁) / W₁)) := by positivity
    have hZ3 : 0 ≤ 2 * C₇ * (C₆ + 1) ^ 2 * Real.sqrt Ar * ((W₂ / W₁) * (1 + B₁) * ℓ ^ 11) := by
      positivity
    rw [e]
    linarith

end Kpz.LaxChain
