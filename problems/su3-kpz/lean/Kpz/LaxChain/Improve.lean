import Kpz.LaxChain.Attainable

/-!
# lem:improve

If `h₀ > 1` is attainable, so is `(5h₀-1)/(h₀+3)`.

Parameters as in the manuscript, with explicit choices: `h = h₀+δ`, `b = (h-1)/4+δ`,
`σ = δ`, where `δ = min(1/2, Dlt/48)`, `Dlt = h'(h₀+3)-(5h₀-1) > 0`; `N = ⌈W^b⌉`,
`s = ⌈W^{b+(h+1)/4+σ}⌉ = ⌈W^{h/2+2δ}⌉`, `Υ = ⌈W^{h+3}⌉`, `β = 1` (the manuscript's
`β = 2+b` is not needed: `Υ^{-1} ≤ W^{-(h+3)}` already suffices), `J ≥ 2` with
`σJ/4 > (h+1)/2+1+b`, `n₀ = ⌈(1+b) log W / log(1/ρ)⌉`, and `W' = W^{1+b-σ} = W^{(h+3)/4}`.
The constants are those of `LConsts` (proof of thm:lax-family: `√ι` for `‖x_k‖`, `A ρ^n`, `A √R₀ α_n`,
`α_n ≤ C_fr n/s²`), and the new row has `s ≥ s₀` once `W` is large.
-/

set_option linter.unusedSectionVars false

noncomputable section

open Real MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal

namespace Kpz

lemma sqrt_rpow_eq {W : ℝ} (hW : 0 ≤ W) (a : ℝ) : Real.sqrt (W ^ a) = W ^ (a / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hW]; ring_nf

end Kpz

set_option linter.unusedSectionVars false

noncomputable section

open Real MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal

namespace Kpz.LaxChain

set_option maxHeartbeats 4000000 in
/-- **lem:improve**. -/
theorem improve (c : LConsts) (h₀ : ℝ) (hh₀ : 1 < h₀) (hat : Attainable c h₀) :
    Attainable c ((5 * h₀ - 1) / (h₀ + 3)) := by
  intro h' hh'
  have hh₀3 : 0 < h₀ + 3 := by linarith
  obtain ⟨Dlt, hDlt⟩ : ∃ Dlt : ℝ, Dlt = h' * (h₀ + 3) - (5 * h₀ - 1) := ⟨_, rfl⟩
  have hDltpos : 0 < Dlt := by
    rw [gt_iff_lt, div_lt_iff₀ hh₀3] at hh'; linarith
  have hh'1 : 1 < h' := by
    have : 1 < (5 * h₀ - 1) / (h₀ + 3) := by rw [lt_div_iff₀ hh₀3]; linarith
    linarith
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (1 / 2) (Dlt / 48) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min (by norm_num) (by linarith)
  have hδ12 : δ ≤ 1 / 2 := by rw [hδ]; exact min_le_left _ _
  have hδDlt : δ ≤ Dlt / 48 := by rw [hδ]; exact min_le_right _ _
  obtain ⟨h, hh_def⟩ : ∃ h : ℝ, h = h₀ + δ := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b : ℝ, b = (h - 1) / 4 + δ := ⟨_, rfl⟩
  have hh1 : 1 < h := by linarith
  have hb0 : 0 < b := by rw [hb_def]; linarith
  obtain ⟨E, hE_def⟩ : ∃ E : ℝ, E = (5 * h - 1) / 4 + 5 * δ := ⟨_, rfl⟩
  have hE : E < h' * ((h + 3) / 4) := by
    rw [hE_def, hh_def]
    have : δ * (25 - h') < Dlt := by nlinarith
    nlinarith
  have hhE : h < E := by rw [hE_def]; linarith
  obtain ⟨J, hJ_def⟩ : ∃ J : ℕ, J = ⌈4 * ((h + 1) / 2 + 1 + b) / δ⌉₊ + 2 := ⟨_, rfl⟩
  have hJ2 : 2 ≤ J := by rw [hJ_def]; exact Nat.le_add_left 2 _
  have hJδ : (h + 1) / 2 + 1 + b < δ * J / 4 := by
    have h1 : 4 * ((h + 1) / 2 + 1 + b) / δ ≤ (⌈4 * ((h + 1) / 2 + 1 + b) / δ⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h2 : ((J : ℕ) : ℝ) = (⌈4 * ((h + 1) / 2 + 1 + b) / δ⌉₊ : ℝ) + 2 := by
      rw [hJ_def]; push_cast; ring
    rw [h2]
    rw [div_le_iff₀ hδ0] at h1
    nlinarith
  clear hJ_def hδ
  obtain ⟨W₀, hW₀⟩ := hat h (by rw [hh_def]; linarith)
  obtain ⟨ρ, hρ_def⟩ : ∃ ρ : ℝ, ρ = c.ρ := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := hρ_def ▸ c.ρ_pos
  have hρ1 : ρ < 1 := hρ_def ▸ c.ρ_lt_one
  have hA := c.A_pos
  have hCf := c.Cfr_nonneg
  have hι := c.ι_pos
  obtain ⟨L, hL_def⟩ : ∃ L : ℝ, L = Real.log (1 / ρ) := ⟨_, rfl⟩
  have hLpos : 0 < L := by rw [hL_def]; exact Real.log_pos (by rw [lt_div_iff₀ hρ0]; linarith)
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = c.Cstar * ((J : ℝ) + 1) ^ ((3 : ℝ) / 2) := ⟨_, rfl⟩
  have hC₁pos : 0 < C₁ := by rw [hC₁]; have := c.Cstar_pos; positivity
  obtain ⟨tgt, htgt⟩ : ∃ tgt : ℝ, tgt = -((h + 3) / 4) := ⟨_, rfl⟩
  -- the eventual conditions
  have ev : ∀ᶠ W : ℝ in atTop,
      (1 ≤ W ∧ W₀ ≤ W ∧ 2 ≤ W) ∧ (3 * W ^ (0 : ℝ) ≤ 1 * W ^ (h + 3)) ∧
      (3 * W ^ (0 : ℝ) ≤ (1 / 2) * W ^ (h + δ)) ∧
      (2 * c.Cloc * (h + 4) ^ 2 * Real.log W ^ 2 * W ^ h ≤ (1 / 2) * W ^ (h + δ)) ∧
      (C₁ * W ^ (-(3 * δ / 2)) ≤ c.eps0 * W ^ (0 : ℝ)) ∧
      (((J : ℝ) + 1) * W ^ (-(h / 4 + δ)) ≤ c.eps0 * W ^ (0 : ℝ)) ∧
      (3 * W ^ (-(1 + b)) ≤ (1 / 12) * W ^ tgt) ∧
      (2 * (1 + b) / L * Real.log W ^ 1 * W ^ (-(1 + b)) ≤ (1 / 12) * W ^ tgt) ∧
      (2 * Real.sqrt c.ι * W ^ (-(h + 3)) ≤ (1 / 6) * W ^ tgt) ∧
      (4 * c.A * W ^ (-(3 / 2 + b)) ≤ (1 / 6) * W ^ tgt) ∧
      (4 * c.Cblk * C₁ ^ ((J : ℝ) / 2) * W ^ (-1 / 2 + (h + δ) / 2 - 3 * δ * J / 4)
        ≤ (1 / 6) * W ^ tgt) ∧
      (8 * c.A * c.Cfr * W ^ (tgt - 5 * δ / 2) ≤ (1 / 6) * W ^ tgt) ∧
      (9 * W ^ E ≤ 1 * W ^ (h' * ((h + 3) / 4))) ∧
      ((c.s0 : ℝ) * W ^ (0 : ℝ) ≤ 1 * W ^ (h / 2 + 2 * δ)) := by
    refine (eventually_ge_atTop 1).and ((eventually_ge_atTop W₀).and (eventually_ge_atTop 2))
      |>.and ?_
    refine (ev_rpow_le 3 (by linarith) one_pos).and ?_
    refine (ev_rpow_le 3 (by linarith) (by norm_num)).and ?_
    refine (ev_logpow_rpow_le _ 2 (by linarith) (by norm_num)).and ?_
    refine (ev_rpow_le C₁ (by linarith) c.eps0_pos).and ?_
    refine (ev_rpow_le _ (by linarith) c.eps0_pos).and ?_
    refine (ev_rpow_le 3 (by rw [htgt]; linarith) (by norm_num)).and ?_
    refine (ev_logpow_rpow_le _ 1 (by rw [htgt]; linarith) (by norm_num)).and ?_
    refine (ev_rpow_le _ (by rw [htgt]; linarith) (by norm_num)).and ?_
    refine (ev_rpow_le _ (by rw [htgt]; linarith) (by norm_num)).and ?_
    refine (ev_rpow_le _ (by rw [htgt]; nlinarith) (by norm_num)).and ?_
    refine (ev_rpow_le _ (by linarith) (by norm_num)).and ?_
    refine (ev_rpow_le 9 hE one_pos).and ?_
    exact ev_rpow_le _ (by linarith) one_pos
  obtain ⟨Wt, hWt⟩ := eventually_atTop.mp ev
  have hWt1 : 1 ≤ Wt := (hWt Wt le_rfl).1.1
  have hh34 : 0 < (h + 3) / 4 := by linarith
  refine ⟨Wt ^ ((h + 3) / 4), ?_⟩
  intro H _ _ _ k I S F hI W' hW'
  -- the base parameter W
  obtain ⟨W, hW_def⟩ : ∃ W : ℝ, W = W' ^ (4 / (h + 3)) := ⟨_, rfl⟩
  have hW'1 : 1 ≤ W' := le_trans (Real.one_le_rpow hWt1 hh34.le) hW'
  have hW'0 : 0 < W' := by linarith
  have hWW' : W ^ ((h + 3) / 4) = W' := by
    rw [hW_def, ← Real.rpow_mul hW'0.le]
    have : 4 / (h + 3) * ((h + 3) / 4) = 1 := by field_simp
    rw [this, Real.rpow_one]
  have hWge : Wt ≤ W := by
    have := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hW'
      (div_pos (by norm_num) (by linarith) : (0 : ℝ) < 4 / (h + 3)).le
    rw [← Real.rpow_mul (by linarith)] at this
    rw [hW_def]
    have e : (h + 3) / 4 * (4 / (h + 3)) = 1 := by field_simp
    rwa [e, Real.rpow_one] at this
  obtain ⟨⟨hW1, hWW₀, hW2⟩, hc3, hc3b, hcR, hclam, hcJ, hcT1a, hcT1b, hcT2, hcT3, hcT4, hcT5,
    hcost, hcs0⟩ := hWt W hWge
  clear hWt ev
  have hW0 : 0 < W := by linarith
  simp only [Real.rpow_zero, mul_one, one_mul] at hc3 hc3b hclam hcJ hcost hcs0
  -- the product G at level W
  obtain ⟨G, hG, hGx, hGc⟩ := hW₀ H k I S F hI W hWW₀
  obtain ⟨Υ, hΥ_def⟩ : ∃ Υ : ℕ, Υ = ⌈W ^ (h + 3)⌉₊ := ⟨_, rfl⟩
  have hWh3 : 1 ≤ W ^ (h + 3) := Real.one_le_rpow hW1 (by linarith)
  have hΥge : W ^ (h + 3) ≤ Υ := hΥ_def ▸ Nat.le_ceil _
  have hΥle : (Υ : ℝ) ≤ 2 * W ^ (h + 3) := hΥ_def ▸ ceil_le_two_mul hWh3
  clear hΥ_def
  have hΥ3 : 3 ≤ Υ := by exact_mod_cast (hc3.trans hΥge)
  have hWh_le : W ^ h ≤ W ^ (h + 3) := Real.rpow_le_rpow_of_exponent_le hW1 (by linarith)
  have hcostΥ : cost G ≤ Υ := by exact_mod_cast hGc.trans (hWh_le.trans hΥge)
  have hsΥ : ∀ p ∈ G, p.1 ≤ Υ := fun p hp => (le_cost_of_mem hG.valid hp).trans hcostΥ
  obtain ⟨R₀, hR₀2, hR₀le, hstep⟩ :=
    F.step hI G hG W hW0 hGx 1 Υ le_rfl hΥ3 hcostΥ hsΥ
  -- logarithmic bound for Υ
  have hlogΥ0 : 0 ≤ Real.log Υ := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Υ))
  have hlogW : Real.log 2 ≤ Real.log W := Real.log_le_log (by norm_num) hW2
  have hlogΥ : Real.log Υ ≤ (h + 4) * Real.log W := by
    have h1 : Real.log Υ ≤ Real.log (2 * W ^ (h + 3)) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < Υ)) hΥle
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hW0] at h1
    nlinarith
  have hWh1 : 1 ≤ W ^ h := Real.one_le_rpow hW1 (by linarith)
  -- r = R₀+1 ≤ W^{h+δ}
  have hr : (R₀ : ℝ) + 1 ≤ W ^ (h + δ) := by
    have hX : c.Cloc * (1 : ℕ) * Real.log Υ ^ 2 * (1 + (cost G : ℝ))
        ≤ 2 * c.Cloc * (h + 4) ^ 2 * Real.log W ^ 2 * W ^ h := by
      have hC := c.Cloc_pos
      have h1 : Real.log Υ ^ 2 ≤ ((h + 4) * Real.log W) ^ 2 := by gcongr
      have h2 : 1 + (cost G : ℝ) ≤ 2 * W ^ h := by linarith
      push_cast
      calc c.Cloc * 1 * Real.log Υ ^ 2 * (1 + (cost G : ℝ))
          ≤ c.Cloc * 1 * ((h + 4) * Real.log W) ^ 2 * (2 * W ^ h) := by gcongr
        _ = 2 * c.Cloc * (h + 4) ^ 2 * Real.log W ^ 2 * W ^ h := by ring
    have hX0 : 0 ≤ c.Cloc * (1 : ℕ) * Real.log Υ ^ 2 * (1 + (cost G : ℝ)) := by
      have := c.Cloc_pos; positivity
    have : (R₀ : ℝ) ≤ 2 + c.Cloc * (1 : ℕ) * Real.log Υ ^ 2 * (1 + (cost G : ℝ)) :=
      hR₀le.trans (max_le (by linarith) (by linarith))
    linarith
  have hsqr : Real.sqrt ((R₀ : ℝ) + 1) ≤ W ^ ((h + δ) / 2) := by
    rw [← sqrt_rpow_eq hW0.le]; exact Real.sqrt_le_sqrt hr
  have hsqR : Real.sqrt (R₀ : ℝ) ≤ W ^ ((h + δ) / 2) :=
    (Real.sqrt_le_sqrt (by linarith)).trans hsqr
  -- the row parameters
  obtain ⟨as, has_def⟩ : ∃ as : ℝ, as = h / 2 + 2 * δ := ⟨_, rfl⟩
  obtain ⟨s, hs_def⟩ : ∃ s : ℕ, s = ⌈W ^ as⌉₊ := ⟨_, rfl⟩
  have hWas1 : 1 ≤ W ^ as := Real.one_le_rpow hW1 (by rw [has_def]; linarith)
  have hsge : W ^ as ≤ s := hs_def ▸ Nat.le_ceil _
  have hsle : (s : ℝ) ≤ 2 * W ^ as := hs_def ▸ ceil_le_two_mul hWas1
  clear hs_def
  have hs1 : 1 ≤ s := by exact_mod_cast hWas1.trans hsge
  have hss0 : c.s0 ≤ s := by
    have : (c.s0 : ℝ) ≤ s := hcs0.trans (by rw [← has_def]; exact hsge)
    exact_mod_cast this
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  have hs2 : W ^ (h + 4 * δ) ≤ (s : ℝ) ^ 2 := by
    have : W ^ (h + 4 * δ) = (W ^ as) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hW0.le]; congr 1; rw [has_def]; push_cast; ring
    rw [this]; gcongr
  obtain ⟨N, hN_def⟩ : ∃ N : ℕ, N = ⌈W ^ b⌉₊ := ⟨_, rfl⟩
  have hWb1 : 1 ≤ W ^ b := Real.one_le_rpow hW1 hb0.le
  have hNge : W ^ b ≤ N := hN_def ▸ Nat.le_ceil _
  have hNle : (N : ℝ) ≤ 2 * W ^ b := hN_def ▸ ceil_le_two_mul hWb1
  clear hN_def
  have hN1 : 1 ≤ N := by exact_mod_cast hWb1.trans hNge
  obtain ⟨n₀, hn₀_def⟩ : ∃ n₀ : ℕ, n₀ = ⌈(1 + b) * Real.log W / L⌉₊ := ⟨_, rfl⟩
  have hn₀le : (n₀ : ℝ) ≤ (1 + b) * Real.log W / L + 1 := by
    rw [hn₀_def]
    have := Nat.ceil_lt_add_one
      (show (0 : ℝ) ≤ (1 + b) * Real.log W / L by
        have := Real.log_nonneg hW1; positivity)
    linarith
  have hρn₀ : ρ ^ n₀ ≤ W ^ (-(1 + b)) := by rw [hn₀_def, hL_def]; exact rho_pow_ceil_le hρ0 hρ1 hW1
  clear hn₀_def
  -- block hypotheses
  have hlam : c.lam R₀ s J ≤ C₁ * W ^ (-(3 * δ / 2)) := by
    unfold LConsts.lam
    rw [div_le_iff₀ hs0]
    calc c.Cstar * ((J : ℝ) + 1) ^ ((3 : ℝ) / 2) * Real.sqrt ((R₀ : ℝ) + 1)
        ≤ C₁ * W ^ ((h + δ) / 2) := by have := c.Cstar_pos; rw [hC₁]; gcongr
      _ = C₁ * W ^ (-(3 * δ / 2)) * W ^ as := by
          rw [mul_assoc, ← Real.rpow_add hW0]; congr 2; rw [has_def]; ring
      _ ≤ C₁ * W ^ (-(3 * δ / 2)) * s := by gcongr
  have hlam_eps : c.lam R₀ s J ≤ c.eps0 := hlam.trans hclam
  have hJeps : ((J : ℝ) + 1) / Real.sqrt ((s : ℝ) + 1) ≤ c.eps0 := by
    have hsq : W ^ (h / 4 + δ) ≤ Real.sqrt ((s : ℝ) + 1) := by
      have : W ^ (h / 4 + δ) = Real.sqrt (W ^ as) := by
        rw [sqrt_rpow_eq hW0.le]; congr 1; rw [has_def]; ring
      rw [this]; exact Real.sqrt_le_sqrt (by linarith)
    have hpos : 0 < W ^ (h / 4 + δ) := by positivity
    calc ((J : ℝ) + 1) / Real.sqrt ((s : ℝ) + 1) ≤ ((J : ℝ) + 1) / W ^ (h / 4 + δ) := by
          gcongr
      _ = ((J : ℝ) + 1) * W ^ (-(h / 4 + δ)) := by rw [Real.rpow_neg hW0.le]; ring
      _ ≤ c.eps0 := hcJ
  have hmain := hstep s J N n₀ hss0 hJ2 hlam_eps hJeps hN1
  rw [← hρ_def] at hmain
  -- ε = Υ⁻¹
  have hε : ((Υ : ℝ) ^ (1 : ℕ))⁻¹ ≤ W ^ (-(h + 3)) := by
    rw [pow_one, Real.rpow_neg hW0.le]
    exact inv_anti₀ (by positivity) hΥge
  have hε0 : 0 ≤ ((Υ : ℝ) ^ (1 : ℕ))⁻¹ := by positivity
  have hsqW : Real.sqrt W⁻¹ = W ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_inv, Real.sqrt_eq_rpow, Real.rpow_neg hW0.le]
  have hεhalf : W ^ (-(h + 3)) ≤ W ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hW1 (by linarith)
  have hpref : Real.sqrt W⁻¹ + ((Υ : ℝ) ^ (1 : ℕ))⁻¹ ≤ 2 * W ^ (-(1 / 2 : ℝ)) := by
    rw [hsqW]; linarith
  -- the five terms
  have hT1 : (1 + 2 * (n₀ : ℝ)) / (N * W)
      ≤ 3 * W ^ (-(1 + b)) + 2 * (1 + b) / L * Real.log W ^ 1 * W ^ (-(1 + b)) := by
    have hNW : W ^ (1 + b) ≤ N * W := by
      rw [Real.rpow_add hW0, Real.rpow_one, mul_comm]; gcongr
    have hpos : 0 < W ^ (1 + b) := by positivity
    calc (1 + 2 * (n₀ : ℝ)) / (N * W) ≤ (3 + 2 * (1 + b) / L * Real.log W) / W ^ (1 + b) := by
          apply div_le_div₀ (by have := Real.log_nonneg hW1; positivity) _ hpos hNW
          have : 2 * (n₀ : ℝ) ≤ 2 * ((1 + b) * Real.log W / L + 1) := by linarith
          have e : 2 * ((1 + b) * Real.log W / L + 1) = 2 + 2 * (1 + b) / L * Real.log W := by
            ring
          linarith
      _ = _ := by rw [Real.rpow_neg hW0.le, pow_one]; field_simp <;> ring
  have hBr : c.A * ρ ^ n₀
        + c.Cblk * Real.sqrt ((R₀ : ℝ) + 1) * c.lam R₀ s J ^ ((J : ℝ) / 2)
        + c.A * Real.sqrt R₀ * (c.Cfr * N / (s : ℝ) ^ 2)
      ≤ c.A * W ^ (-(1 + b))
        + c.Cblk * C₁ ^ ((J : ℝ) / 2) * W ^ ((h + δ) / 2 - 3 * δ * J / 4)
        + 2 * c.A * c.Cfr * W ^ (tgt - 5 * δ / 2 + 1 / 2) := by
    have hCb := c.Cblk_nonneg
    gcongr ?_ + ?_ + ?_
    · gcongr
    · have hl0 := c.lam_nonneg R₀ s J
      have hpow : c.lam R₀ s J ^ ((J : ℝ) / 2) ≤ C₁ ^ ((J : ℝ) / 2) * W ^ (-(3 * δ * J / 4)) := by
        calc c.lam R₀ s J ^ ((J : ℝ) / 2) ≤ (C₁ * W ^ (-(3 * δ / 2))) ^ ((J : ℝ) / 2) := by
              gcongr
          _ = C₁ ^ ((J : ℝ) / 2) * W ^ (-(3 * δ * J / 4)) := by
              rw [Real.mul_rpow hC₁pos.le (by positivity), ← Real.rpow_mul hW0.le]
              congr 2; ring
      calc c.Cblk * Real.sqrt ((R₀ : ℝ) + 1) * c.lam R₀ s J ^ ((J : ℝ) / 2)
          ≤ c.Cblk * W ^ ((h + δ) / 2) * (C₁ ^ ((J : ℝ) / 2) * W ^ (-(3 * δ * J / 4))) := by
            gcongr
        _ = c.Cblk * C₁ ^ ((J : ℝ) / 2) * W ^ ((h + δ) / 2 - 3 * δ * J / 4) := by
            rw [sub_eq_add_neg, Real.rpow_add hW0]; ring
    · have hs2pos : 0 < (s : ℝ) ^ 2 := by positivity
      calc c.A * Real.sqrt R₀ * (c.Cfr * N / (s : ℝ) ^ 2)
          ≤ c.A * W ^ ((h + δ) / 2) * (c.Cfr * (2 * W ^ b) / W ^ (h + 4 * δ)) := by
            gcongr
        _ = 2 * c.A * c.Cfr * (W ^ ((h + δ) / 2) * W ^ b * W ^ (-(h + 4 * δ))) := by
            rw [Real.rpow_neg hW0.le]; ring
        _ = 2 * c.A * c.Cfr * W ^ (tgt - 5 * δ / 2 + 1 / 2) := by
            rw [← Real.rpow_add hW0, ← Real.rpow_add hW0]
            congr 2; rw [htgt, hb_def]; ring
  have hBr0 : 0 ≤ c.A * W ^ (-(1 + b))
        + c.Cblk * C₁ ^ ((J : ℝ) / 2) * W ^ ((h + δ) / 2 - 3 * δ * J / 4)
        + 2 * c.A * c.Cfr * W ^ (tgt - 5 * δ / 2 + 1 / 2) := by
    have := c.Cblk_nonneg; positivity
  have hBrOrig0 : 0 ≤ c.A * ρ ^ n₀
        + c.Cblk * Real.sqrt ((R₀ : ℝ) + 1) * c.lam R₀ s J ^ ((J : ℝ) / 2)
        + c.A * Real.sqrt R₀ * (c.Cfr * N / (s : ℝ) ^ 2) := by
    have := c.Cblk_nonneg; have := c.lam_nonneg R₀ s J; positivity
  have hfinal : ‖prodOp F.T ((s, N) :: G) F.x‖ ^ 2 ≤ W ^ tgt := by
    refine hmain.trans ?_
    have hW12 : (0 : ℝ) < W ^ (-(1 / 2 : ℝ)) := by positivity
    have hsplit : 2 * W ^ (-(1 / 2 : ℝ)) * (c.A * W ^ (-(1 + b))
        + c.Cblk * C₁ ^ ((J : ℝ) / 2) * W ^ ((h + δ) / 2 - 3 * δ * J / 4)
        + 2 * c.A * c.Cfr * W ^ (tgt - 5 * δ / 2 + 1 / 2))
        = (2 * c.A * W ^ (-(3 / 2 + b))
          + 2 * c.Cblk * C₁ ^ ((J : ℝ) / 2) * W ^ (-1 / 2 + (h + δ) / 2 - 3 * δ * J / 4)
          + 4 * c.A * c.Cfr * W ^ (tgt - 5 * δ / 2)) := by
      have e1 : W ^ (-(1 / 2 : ℝ)) * W ^ (-(1 + b)) = W ^ (-(3 / 2 + b)) := by
        rw [← Real.rpow_add hW0]; ring_nf
      have e2 : W ^ (-(1 / 2 : ℝ)) * W ^ ((h + δ) / 2 - 3 * δ * J / 4)
          = W ^ (-1 / 2 + (h + δ) / 2 - 3 * δ * J / 4) := by
        rw [← Real.rpow_add hW0]; ring_nf
      have e3 : W ^ (-(1 / 2 : ℝ)) * W ^ (tgt - 5 * δ / 2 + 1 / 2) = W ^ (tgt - 5 * δ / 2) := by
        rw [← Real.rpow_add hW0]; ring_nf
      linear_combination (2 * c.A) * e1 + (2 * c.Cblk * C₁ ^ ((J : ℝ) / 2)) * e2
        + (4 * c.A * c.Cfr) * e3
    calc (1 + 2 * (n₀ : ℝ)) / (N * W) + 2 * (Real.sqrt c.ι * ((Υ : ℝ) ^ (1 : ℕ))⁻¹
          + (Real.sqrt W⁻¹ + ((Υ : ℝ) ^ (1 : ℕ))⁻¹) *
            (c.A * ρ ^ n₀
              + c.Cblk * Real.sqrt ((R₀ : ℝ) + 1) * c.lam R₀ s J ^ ((J : ℝ) / 2)
              + c.A * Real.sqrt R₀ * (c.Cfr * N / (s : ℝ) ^ 2)))
        ≤ (3 * W ^ (-(1 + b)) + 2 * (1 + b) / L * Real.log W ^ 1 * W ^ (-(1 + b)))
          + 2 * (Real.sqrt c.ι * W ^ (-(h + 3)) + (2 * W ^ (-(1 / 2 : ℝ))) *
            (c.A * W ^ (-(1 + b))
              + c.Cblk * C₁ ^ ((J : ℝ) / 2) * W ^ ((h + δ) / 2 - 3 * δ * J / 4)
              + 2 * c.A * c.Cfr * W ^ (tgt - 5 * δ / 2 + 1 / 2))) := by
          gcongr
      _ = 3 * W ^ (-(1 + b)) + 2 * (1 + b) / L * Real.log W ^ 1 * W ^ (-(1 + b))
          + 2 * Real.sqrt c.ι * W ^ (-(h + 3))
          + 2 * (2 * c.A * W ^ (-(3 / 2 + b))
          + 2 * c.Cblk * C₁ ^ ((J : ℝ) / 2) * W ^ (-1 / 2 + (h + δ) / 2 - 3 * δ * J / 4)
          + 4 * c.A * c.Cfr * W ^ (tgt - 5 * δ / 2)) := by rw [← hsplit]; ring
      _ ≤ (1 / 12) * W ^ tgt + (1 / 12) * W ^ tgt + (1 / 6) * W ^ tgt
          + ((1 / 6) * W ^ tgt + (1 / 6) * W ^ tgt + (1 / 6) * W ^ tgt) := by
          linarith
      _ ≤ W ^ tgt := by have : 0 < W ^ tgt := by positivity
                        linarith
  refine ⟨(s, N) :: G, LConsts.LValid.cons hss0 hN1 hG, ?_, ?_⟩
  · rw [htgt, Real.rpow_neg hW0.le, hWW'] at hfinal
    exact hfinal
  · rw [cost_cons]
    push_cast
    have hcost1 : (N : ℝ) * (s : ℝ) ^ 2 ≤ 8 * W ^ E := by
      calc (N : ℝ) * (s : ℝ) ^ 2 ≤ (2 * W ^ b) * (2 * W ^ as) ^ 2 := by gcongr
        _ = 8 * (W ^ b * (W ^ as) ^ 2) := by ring
        _ = 8 * W ^ E := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hW0.le, ← Real.rpow_add hW0]
            congr 2; rw [hE_def, hb_def, has_def]; push_cast; ring
    have hWhE : W ^ h ≤ W ^ E := Real.rpow_le_rpow_of_exponent_le hW1 hhE.le
    have : W' ^ h' = W ^ (h' * ((h + 3) / 4)) := by
      rw [← hWW', ← Real.rpow_mul hW0.le]; ring_nf
    rw [this]
    linarith

end Kpz.LaxChain
