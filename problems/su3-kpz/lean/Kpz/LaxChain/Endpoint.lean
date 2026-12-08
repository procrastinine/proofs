import Kpz.LaxChain.EndpointStep
import Kpz.LaxChain.Current

/-!
# The endpoint bound eq:endpoint of thm:current

* `tt i = i(1 + log i)` and `Φ(L) = √(L log(2+L))`, with their estimates.
* `seed_explicit`: the seed of lem:seed with an explicit cost `K₀³W³` for every `W ≥ 1`.
* `step_seq`: one step of eq:endpoint-induction, as an inequality between real parameters
  `W₁ ≤ W₂`, `R₁`, `R₂` (from `step_explicit`).
* `endpoint_seq`: eq:endpoint-induction, `‖G_i x‖² ≤ W_i⁻¹` and `B(G_i) ≤ W_i R_i` for every
  `i ≥ 1`, with `W_i = exp(i·tt i)`, `R_i = exp(K·tt i)`; this is the manuscript's
  `W_i = exp(i² log(ei))`, `R_i = exp(K i log(ei))`.
* `endpoint_fibre`: eq:endpoint at a good fibre, for `0 < v ≤ 1`.
* `endpoint`: eq:endpoint, `I_k([-v,v]) ≤ C v^{2/3} exp(C Φ(log(1/v)))` for every `k` and
  `0 < v ≤ e⁻¹`, with `C` depending only on the constants: `Kpz.LaxChain.endpoint` for an
  `LChain` (thm:lax-family), `Kpz.endpoint` for a chain of Part I.
-/

set_option linter.unusedSectionVars false

noncomputable section

open Real MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal

namespace Kpz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### The sequences `W_i`, `R_i` -/

/-- `tt i = i (1 + log i) = i log(e i)`; `W_i = exp(i·tt i)`, `R_i = exp(K·tt i)`. -/
def tt (i : ℕ) : ℝ := (i : ℝ) * (1 + Real.log i)

lemma log_nat_nonneg (i : ℕ) : 0 ≤ Real.log i := by
  rcases Nat.eq_zero_or_pos i with h | h
  · simp [h]
  · exact Real.log_nonneg (by exact_mod_cast h)

lemma tt_zero : tt 0 = 0 := by simp [tt]

lemma tt_one : tt 1 = 1 := by simp [tt]

lemma tt_nonneg (i : ℕ) : 0 ≤ tt i :=
  mul_nonneg (Nat.cast_nonneg _) (by linarith [log_nat_nonneg i])

lemma one_add_log_le_tt {i : ℕ} (hi : 1 ≤ i) : 1 + Real.log i ≤ tt i := by
  unfold tt
  have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have := log_nat_nonneg i
  nlinarith

lemma one_le_tt {i : ℕ} (hi : 1 ≤ i) : 1 ≤ tt i := by
  have := one_add_log_le_tt hi
  have := log_nat_nonneg i
  linarith

lemma tt_le_sq {i : ℕ} (hi : 1 ≤ i) : tt i ≤ (i : ℝ) ^ 2 := by
  unfold tt
  have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < i)
  nlinarith

lemma tt_mono {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : tt i ≤ tt j := by
  unfold tt
  have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have h2 : (i : ℝ) ≤ j := by exact_mod_cast hij
  have h3 : Real.log i ≤ Real.log j := Real.log_le_log (by linarith) h2
  have h4 := log_nat_nonneg i
  exact mul_le_mul h2 (by linarith) (by linarith) (by linarith)

lemma log_succ_sub_le {i : ℕ} (hi : 1 ≤ i) :
    (i : ℝ) * (Real.log ((i : ℝ) + 1) - Real.log i) ≤ 1 := by
  have h1 : (0 : ℝ) < i := by exact_mod_cast hi
  have h2 : (i : ℝ) + 1 = i * (1 + 1 / i) := by field_simp
  rw [h2, Real.log_mul h1.ne' (by positivity), add_sub_cancel_left]
  have h3 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / i)
  calc (i : ℝ) * Real.log (1 + 1 / i) ≤ i * (1 + 1 / i - 1) := by gcongr
    _ = 1 := by field_simp <;> ring

lemma tt_succ_sub_ge {i : ℕ} (hi : 1 ≤ i) : 1 + Real.log ((i : ℝ) + 1) ≤ tt (i + 1) - tt i := by
  unfold tt; push_cast
  have h1 : (0 : ℝ) < i := by exact_mod_cast hi
  have h3 : Real.log i ≤ Real.log ((i : ℝ) + 1) := Real.log_le_log h1 (by linarith)
  nlinarith [mul_nonneg h1.le (sub_nonneg.mpr h3)]

lemma att_succ_sub_le {i : ℕ} (hi : 1 ≤ i) :
    ((i : ℝ) + 1) * tt (i + 1) - i * tt i ≤ 3 * tt (i + 1) := by
  have h := log_succ_sub_le hi
  unfold tt; push_cast
  have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have h3 := log_nat_nonneg i
  have h4 : Real.log i ≤ Real.log ((i : ℝ) + 1) := Real.log_le_log (by linarith) (by linarith)
  have h5 : (i : ℝ) * ((i : ℝ) * (Real.log ((i : ℝ) + 1) - Real.log i)) ≤ i * 1 :=
    mul_le_mul_of_nonneg_left h (by linarith)
  have h6 : 0 ≤ ((i : ℝ) + 2) * Real.log ((i : ℝ) + 1) := mul_nonneg (by linarith) (by linarith)
  nlinarith

lemma tt_succ_le {i : ℕ} (hi : 1 ≤ i) : tt (i + 1) ≤ 4 * tt i := by
  unfold tt; push_cast
  have h0 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have h1 : Real.log ((i : ℝ) + 1) ≤ Real.log (2 * i) := Real.log_le_log (by linarith) (by linarith)
  have h2 : Real.log (2 * (i : ℝ)) = Real.log 2 + Real.log i := Real.log_mul (by norm_num) (by linarith)
  have h3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have h4 := log_nat_nonneg i
  have h5 : ((i : ℝ) + 1) * (1 + Real.log ((i : ℝ) + 1)) ≤ ((i : ℝ) + 1) * (2 + Real.log i) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * i - 1) h4]

lemma exp_mul_one_add_log (M n : ℕ) (hn : 1 ≤ n) :
    Real.exp ((M : ℝ) * (1 + Real.log n)) = Real.exp M * (n : ℝ) ^ M := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [mul_add, mul_one, Real.exp_add, Real.exp_nat_mul, Real.exp_log hn0]

lemma Phi_nonneg (L : ℝ) : 0 ≤ Phi L := Real.sqrt_nonneg _

lemma Phi_mono {L₁ L₂ : ℝ} (h0 : 0 ≤ L₁) (h : L₁ ≤ L₂) : Phi L₁ ≤ Phi L₂ := by
  unfold Phi
  apply Real.sqrt_le_sqrt
  have h1 : Real.log (2 + L₁) ≤ Real.log (2 + L₂) := Real.log_le_log (by linarith) (by linarith)
  have h2 : 0 ≤ Real.log (2 + L₁) := Real.log_nonneg (by linarith)
  exact mul_le_mul h h1 h2 (by linarith)

end Kpz

set_option linter.unusedSectionVars false

noncomputable section

open Real MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal

namespace Kpz.LaxChain

/-! ### The seed with explicit cost -/

/-- lem:seed with explicit cost (proof of lem:seed): for every `W ≥ 1` a one-row product with
`‖F x‖² ≤ W⁻¹` and cost `≤ K₀³ W³`. -/
theorem seed_explicit (c : LConsts) : ∃ K₀ : ℝ, 1 ≤ K₀ ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (k : ℝ) (I S : Measure ℝ) (F : LFibre c H k I S), I univ = ENNReal.ofReal c.ι →
      ∀ W : ℝ, 1 ≤ W → ∃ G : List (ℕ × ℕ), c.LValid G ∧ ‖prodOp F.T G F.x‖ ^ 2 ≤ W⁻¹ ∧
        (cost G : ℝ) ≤ K₀ ^ 3 * W ^ 3 := by
  have hρ1 := c.ρ_lt_one
  set A₀ : ℝ := c.ι + 2 * c.A / (1 - c.ρ) + 2 * c.A * c.Cfr with hA₀
  have hA₀pos : 0 < A₀ := by
    have : 0 < 1 - c.ρ := by linarith
    have := c.ι_pos; have := c.A_pos; have := c.Cfr_nonneg
    positivity
  set M : ℝ := ((max c.s0 1 : ℕ) : ℝ) with hM
  have hM1 : (1 : ℝ) ≤ M := by simp [hM]
  refine ⟨M + A₀ + 1, by linarith, ?_⟩
  intro H _ _ _ k I S F hI W hW1
  set s : ℕ := max (max c.s0 1) ⌈A₀ * W⌉₊ with hs_def
  have hs1 : 1 ≤ s := le_max_of_le_left (le_max_right _ _)
  have hss0 : c.s0 ≤ s := le_max_of_le_left (le_max_left _ _)
  have hsA : A₀ * W ≤ s := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have hsK : (s : ℝ) ≤ (M + A₀ + 1) * W := by
    have h1 : (s : ℝ) ≤ M + (A₀ * W + 1) := by
      rw [hs_def, Nat.cast_max]
      apply max_le
      · have : (0 : ℝ) ≤ A₀ * W + 1 := by positivity
        rw [hM]; linarith
      · have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ A₀ * W)
        linarith
    calc (s : ℝ) ≤ M + (A₀ * W + 1) := h1
      _ ≤ M * W + (A₀ * W + W) := by nlinarith
      _ = (M + A₀ + 1) * W := by ring
  refine ⟨[(s, s)], ?_, ?_, ?_⟩
  · intro p hp; simp at hp; subst hp; exact ⟨hss0, hs1⟩
  · refine (F.seed_bound hI s hss0).trans ?_
    rw [← hA₀, div_le_iff₀ (by exact_mod_cast hs1), inv_mul_eq_div, le_div_iff₀ (by linarith)]
    linarith
  · simp only [cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    push_cast
    have h0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    calc (s : ℝ) * (s : ℝ) ^ 2 = (s : ℝ) ^ 3 := by ring
      _ ≤ ((M + A₀ + 1) * W) ^ 3 := by gcongr
      _ = (M + A₀ + 1) ^ 3 * W ^ 3 := by ring

/-! ### One step of the induction, in real parameters -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- One step of eq:endpoint-induction, in terms of real parameters: if
`‖G x‖² ≤ W₁⁻¹`, `B(G) ≤ W₁R₁`, `log(3 + W₂ + W₁R₁) ≤ Λ`, `2R₁(1 + 2AΛ¹¹) ≤ R₂` and
`2√2 A (W₂/W₁)² Λ³ √R₁ ≤ R₂`, then the row step gives `‖G' x‖² ≤ W₂⁻¹`, `B(G') ≤ W₂R₂`. -/
theorem step_seq {c : LConsts} {k : ℝ} {I S : Measure ℝ} (F : LFibre c H k I S) (A : ℝ)
    (hA : 0 < A)
    (hstep : ∀ G : List (ℕ × ℕ), c.LValid G → ∀ W₁ W₂ : ℝ, 1 ≤ W₁ → W₁ ≤ W₂ →
      ‖prodOp F.T G F.x‖ ^ 2 ≤ W₁⁻¹ →
      ∃ G' : List (ℕ × ℕ), c.LValid G' ∧ ‖prodOp F.T G' F.x‖ ^ 2 ≤ W₂⁻¹ ∧
        (cost G' : ℝ) ≤ cost G + A * ((W₂ / W₁) * (1 + cost G) * Real.log (3 + W₂ + cost G) ^ 11
          + W₂ * (W₂ / W₁) ^ 2 * Real.log (3 + W₂ + cost G) ^ 3
            * Real.sqrt ((1 + cost G) / W₁)))
    (W₁ W₂ R₁ R₂ Λ : ℝ) (hW₁ : 1 ≤ W₁) (hW : W₁ ≤ W₂) (hR₁ : 1 ≤ R₁)
    (hΛ : Real.log (3 + W₂ + W₁ * R₁) ≤ Λ)
    (h2 : 2 * R₁ * (1 + 2 * A * Λ ^ 11) ≤ R₂)
    (h3 : 2 * Real.sqrt 2 * A * (W₂ / W₁) ^ 2 * Λ ^ 3 * Real.sqrt R₁ ≤ R₂)
    (G : List (ℕ × ℕ)) (hG : c.LValid G) (hGx : ‖prodOp F.T G F.x‖ ^ 2 ≤ W₁⁻¹)
    (hcost : (cost G : ℝ) ≤ W₁ * R₁) :
    ∃ G' : List (ℕ × ℕ), c.LValid G' ∧ ‖prodOp F.T G' F.x‖ ^ 2 ≤ W₂⁻¹ ∧
      (cost G' : ℝ) ≤ W₂ * R₂ := by
  obtain ⟨G', hG', hx', hc'⟩ := hstep G hG W₁ W₂ hW₁ hW hGx
  refine ⟨G', hG', hx', hc'.trans ?_⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = cost G := ⟨_, rfl⟩
  rw [← hB]; rw [← hB] at hcost
  have hB0 : 0 ≤ B := hB ▸ Nat.cast_nonneg _
  have hW₁0 : 0 < W₁ := by linarith
  have hW₂0 : 0 < W₂ := by linarith
  have hR₁0 : 0 < R₁ := by linarith
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = Real.log (3 + W₂ + B) := ⟨_, rfl⟩
  rw [← hℓ]
  have hℓ0 : 0 ≤ ℓ := hℓ ▸ Real.log_nonneg (by linarith)
  have hℓΛ : ℓ ≤ Λ := by
    rw [hℓ]
    exact (Real.log_le_log (by linarith) (by linarith)).trans hΛ
  have h11 : ℓ ^ 11 ≤ Λ ^ 11 := pow_le_pow_left₀ hℓ0 hℓΛ 11
  have h3' : ℓ ^ 3 ≤ Λ ^ 3 := pow_le_pow_left₀ hℓ0 hℓΛ 3
  have hΛ0 : 0 ≤ Λ := hℓ0.trans hℓΛ
  have hP : 1 ≤ W₁ * R₁ := one_le_mul_of_one_le_of_one_le hW₁ hR₁
  have h1B : 1 + B ≤ 2 * (W₁ * R₁) := by linarith
  have hq0 : 0 ≤ W₂ / W₁ := by positivity
  have ht1 : (W₂ / W₁) * (1 + B) * ℓ ^ 11 ≤ 2 * W₂ * R₁ * Λ ^ 11 := by
    calc (W₂ / W₁) * (1 + B) * ℓ ^ 11 ≤ (W₂ / W₁) * (2 * (W₁ * R₁)) * Λ ^ 11 := by
          gcongr
      _ = 2 * W₂ * R₁ * Λ ^ 11 := by field_simp
  have hsq : Real.sqrt ((1 + B) / W₁) ≤ Real.sqrt 2 * Real.sqrt R₁ := by
    rw [← Real.sqrt_mul (by norm_num)]
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ hW₁0]; linarith
  have ht2 : W₂ * (W₂ / W₁) ^ 2 * ℓ ^ 3 * Real.sqrt ((1 + B) / W₁)
      ≤ W₂ * (W₂ / W₁) ^ 2 * Λ ^ 3 * (Real.sqrt 2 * Real.sqrt R₁) := by
    gcongr
  have e1 : W₂ * (R₁ * (1 + 2 * A * Λ ^ 11)) ≤ W₂ * (R₂ / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hW₂0.le
  have e2 : W₂ * (Real.sqrt 2 * A * (W₂ / W₁) ^ 2 * Λ ^ 3 * Real.sqrt R₁) ≤ W₂ * (R₂ / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hW₂0.le
  calc B + A * ((W₂ / W₁) * (1 + B) * ℓ ^ 11
        + W₂ * (W₂ / W₁) ^ 2 * ℓ ^ 3 * Real.sqrt ((1 + B) / W₁))
      ≤ W₁ * R₁ + A * (2 * W₂ * R₁ * Λ ^ 11
        + W₂ * (W₂ / W₁) ^ 2 * Λ ^ 3 * (Real.sqrt 2 * Real.sqrt R₁)) := by
        gcongr
    _ ≤ W₂ * R₁ + A * (2 * W₂ * R₁ * Λ ^ 11
        + W₂ * (W₂ / W₁) ^ 2 * Λ ^ 3 * (Real.sqrt 2 * Real.sqrt R₁)) := by
        gcongr
    _ = W₂ * (R₁ * (1 + 2 * A * Λ ^ 11))
        + W₂ * (Real.sqrt 2 * A * (W₂ / W₁) ^ 2 * Λ ^ 3 * Real.sqrt R₁) := by ring
    _ ≤ W₂ * (R₂ / 2) + W₂ * (R₂ / 2) := add_le_add e1 e2
    _ = W₂ * R₂ := by ring

/-! ### eq:endpoint-induction -/

set_option maxHeartbeats 1000000 in
/-- **eq:endpoint-induction**: there is `K` such that at every good fibre and for
every `i ≥ 1` there is a product `G_i` with `‖G_i x‖² ≤ W_i⁻¹` and `B(G_i) ≤ W_i R_i`, where
`W_i = exp(i·tt i)`, `R_i = exp(K·tt i)`. -/
theorem endpoint_seq (c : LConsts) : ∃ K : ℕ, 12 ≤ K ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (k : ℝ) (I S : Measure ℝ) (F : LFibre c H k I S), I univ = ENNReal.ofReal c.ι →
      ∀ i : ℕ, 1 ≤ i → ∃ G : List (ℕ × ℕ), c.LValid G ∧
        ‖prodOp F.T G F.x‖ ^ 2 ≤ (Real.exp ((i : ℝ) * tt i))⁻¹ ∧
        (cost G : ℝ) ≤ Real.exp ((i : ℝ) * tt i) * Real.exp ((K : ℝ) * tt i) := by
  obtain ⟨K₀, hK₀1, hseed⟩ := seed_explicit c
  obtain ⟨A, hA, hstep⟩ := step_explicit c
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 2 * (1 + 2 * A * 10 ^ 11) + 4000 * A + K₀ ^ 3 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 33 + ⌈X⌉₊ := ⟨_, rfl⟩
  have hM33 : 33 ≤ M := by omega
  have hMX : X ≤ (M : ℝ) := by
    rw [hM]; push_cast
    have := Nat.le_ceil X; linarith
  have hexpM : X ≤ Real.exp M := by
    have := Real.add_one_le_exp (M : ℝ); linarith
  have hK₀3 : 0 ≤ K₀ ^ 3 := by positivity
  have hA0 : 0 ≤ A := hA.le
  have hE1 : 2 * (1 + 2 * A * 10 ^ 11) ≤ Real.exp M := by rw [hX] at hexpM; linarith
  have hE2 : 4000 * A ≤ Real.exp M := by rw [hX] at hexpM; nlinarith
  have hE3 : K₀ ^ 3 ≤ Real.exp M := by rw [hX] at hexpM; nlinarith
  refine ⟨2 * M + 12, by omega, ?_⟩
  intro H _ _ _ k I S F hI
  have hKr : ((2 * M + 12 : ℕ) : ℝ) = 2 * (M : ℝ) + 12 := by push_cast; ring
  -- seed case `4i ≤ K`
  have hseedcase : ∀ i : ℕ, 1 ≤ i → 4 * i ≤ 2 * M + 12 → ∃ G : List (ℕ × ℕ), c.LValid G ∧
      ‖prodOp F.T G F.x‖ ^ 2 ≤ (Real.exp ((i : ℝ) * tt i))⁻¹ ∧
      (cost G : ℝ) ≤ Real.exp ((i : ℝ) * tt i)
        * Real.exp (((2 * M + 12 : ℕ) : ℝ) * tt i) := by
    intro i hi h4
    have ht1 := one_le_tt hi
    obtain ⟨t, ht⟩ : ∃ t, t = tt i := ⟨_, rfl⟩
    rw [← ht] at ht1 ⊢
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    obtain ⟨G, hG, hx, hc⟩ := hseed H k I S F hI (Real.exp ((i : ℝ) * t))
      (Real.one_le_exp (by positivity))
    refine ⟨G, hG, hx, hc.trans ?_⟩
    rw [hKr]
    have h4' : 2 * (i : ℝ) ≤ M + 6 := by
      have : (4 * i : ℕ) ≤ (2 * M + 12 : ℕ) := h4
      have : (4 * (i : ℝ)) ≤ 2 * M + 12 := by exact_mod_cast this
      linarith
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    have e1 : K₀ ^ 3 ≤ Real.exp ((M + 6) * t) :=
      hE3.trans (Real.exp_le_exp.mpr (by nlinarith))
    have e2 : Real.exp ((i : ℝ) * t + (i : ℝ) * t) ≤ Real.exp ((M + 6) * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc K₀ ^ 3 * Real.exp ((i : ℝ) * t) ^ 3
        = Real.exp ((i : ℝ) * t) * (K₀ ^ 3 * Real.exp ((i : ℝ) * t + (i : ℝ) * t)) := by
          rw [Real.exp_add]; ring
      _ ≤ Real.exp ((i : ℝ) * t) * (Real.exp ((M + 6) * t) * Real.exp ((M + 6) * t)) := by
          gcongr
      _ = Real.exp ((i : ℝ) * t) * Real.exp ((2 * (M : ℝ) + 12) * t) := by
          rw [← Real.exp_add]; ring_nf
  -- step case `4(i+1) > K`
  have hstepcase : ∀ i : ℕ, 1 ≤ i → (∃ G : List (ℕ × ℕ), c.LValid G ∧
      ‖prodOp F.T G F.x‖ ^ 2 ≤ (Real.exp ((i : ℝ) * tt i))⁻¹ ∧
      (cost G : ℝ) ≤ Real.exp ((i : ℝ) * tt i)
        * Real.exp (((2 * M + 12 : ℕ) : ℝ) * tt i)) → 2 * M + 12 < 4 * (i + 1) →
      ∃ G : List (ℕ × ℕ), c.LValid G ∧
      ‖prodOp F.T G F.x‖ ^ 2 ≤ (Real.exp (((i + 1 : ℕ) : ℝ) * tt (i + 1)))⁻¹ ∧
      (cost G : ℝ) ≤ Real.exp (((i + 1 : ℕ) : ℝ) * tt (i + 1))
        * Real.exp (((2 * M + 12 : ℕ) : ℝ) * tt (i + 1)) := by
    intro i hi ⟨G, hG, hx, hc⟩ hK
    have ht1 := one_le_tt hi
    have ht'1 := one_le_tt (show 1 ≤ i + 1 by omega)
    have htt := tt_mono hi (show i ≤ i + 1 by omega)
    have hdiff := tt_succ_sub_ge hi
    have hadiff := att_succ_sub_le hi
    have hsq' := tt_le_sq (show 1 ≤ i + 1 by omega)
    have hlog1 := one_add_log_le_tt (show 1 ≤ i + 1 by omega)
    obtain ⟨t, ht⟩ : ∃ t, t = tt i := ⟨_, rfl⟩
    obtain ⟨t', ht'⟩ : ∃ t', t' = tt (i + 1) := ⟨_, rfl⟩
    rw [← ht] at ht1 htt hdiff hadiff hx hc
    rw [← ht'] at ht'1 htt hdiff hadiff hsq' hlog1 ⊢
    rw [hKr] at hc ⊢
    push_cast at hsq' hlog1 ⊢
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    have hM33r : (33 : ℝ) ≤ M := by exact_mod_cast hM33
    have hK4 : 2 * (M : ℝ) + 12 ≤ 4 * ((i : ℝ) + 1) := by
      have : (2 * M + 12 : ℕ) ≤ 4 * (i + 1) := hK.le
      have : ((2 * M + 12 : ℕ) : ℝ) ≤ ((4 * (i + 1) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this; linarith
    obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (i : ℝ) + 1 := ⟨_, rfl⟩
    rw [← hn] at hsq' hlog1 hadiff hdiff hK4 ⊢
    have hn1 : 1 ≤ n := by linarith
    have hlogn := Real.log_nonneg hn1
    have hexpn : Real.exp ((M : ℝ) * (1 + Real.log n)) = Real.exp M * n ^ M := by
      have := exp_mul_one_add_log M (i + 1) (by omega)
      rw [hn]; push_cast at this; exact this
    have hnpow : n ^ 33 ≤ n ^ M := pow_le_pow_right₀ hn1 hM33
    have hnpow9 : n ^ 9 ≤ n ^ M := pow_le_pow_right₀ hn1 (by omega)
    have hn33 : 1 ≤ n ^ 33 := one_le_pow₀ hn1
    have hexpM0 := Real.exp_pos (M : ℝ)
    -- the parameters
    have ha0 : 0 ≤ (i : ℝ) * t := by positivity
    have hat : (i : ℝ) * t ≤ n * t' := mul_le_mul (by linarith) htt (by linarith) (by linarith)
    have hr : (2 * (M : ℝ) + 12) * t ≤ (2 * (M : ℝ) + 12) * t' :=
      mul_le_mul_of_nonneg_left htt (by linarith)
    have ha'1 : 1 ≤ n * t' := one_le_mul_of_one_le_of_one_le hn1 ht'1
    have ha'3 : n * t' ≤ n ^ 3 := by
      calc n * t' ≤ n * n ^ 2 := mul_le_mul_of_nonneg_left hsq' (by linarith)
        _ = n ^ 3 := by ring
    apply step_seq F A hA (hstep H k I S F hI) (Real.exp ((i : ℝ) * t)) (Real.exp (n * t'))
      (Real.exp ((2 * (M : ℝ) + 12) * t)) (Real.exp ((2 * (M : ℝ) + 12) * t')) (10 * n ^ 3)
      (Real.one_le_exp ha0) (Real.exp_le_exp.mpr hat) (Real.one_le_exp (by positivity))
      ?_ ?_ ?_ G hG hx hc
    · -- `log(3 + W₂ + W₁R₁) ≤ Λ`
      have hsum : (i : ℝ) * t + (2 * (M : ℝ) + 12) * t ≤ 5 * (n * t') := by
        have : (2 * (M : ℝ) + 12) * t' ≤ 4 * n * t' := by
          have := mul_le_mul_of_nonneg_right hK4 (by linarith : (0 : ℝ) ≤ t'); linarith
        linarith
      have h5 : 3 + Real.exp (n * t') + Real.exp ((i : ℝ) * t) * Real.exp ((2 * (M : ℝ) + 12) * t)
          ≤ 5 * Real.exp (5 * (n * t')) := by
        rw [← Real.exp_add]
        have e1 : Real.exp (n * t') ≤ Real.exp (5 * (n * t')) := Real.exp_le_exp.mpr (by linarith)
        have e2 := Real.exp_le_exp.mpr hsum
        have e3 : 1 ≤ Real.exp (5 * (n * t')) := Real.one_le_exp (by linarith)
        linarith
      have hlog5 : Real.log 5 ≤ 4 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5); linarith
      calc Real.log (3 + Real.exp (n * t') + Real.exp ((i : ℝ) * t)
            * Real.exp ((2 * (M : ℝ) + 12) * t))
          ≤ Real.log (5 * Real.exp (5 * (n * t'))) := Real.log_le_log (by positivity) h5
        _ = Real.log 5 + 5 * (n * t') := by
            rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
        _ ≤ 10 * n ^ 3 := by linarith
    · -- `2R₁(1 + 2AΛ¹¹) ≤ R₂`
      have hgrow : Real.exp M * n ^ M
          ≤ Real.exp ((2 * (M : ℝ) + 12) * t' - (2 * (M : ℝ) + 12) * t) := by
        rw [← hexpn]; apply Real.exp_le_exp.mpr
        have : (M : ℝ) * (1 + Real.log n) ≤ (2 * (M : ℝ) + 12) * (t' - t) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
        linarith
      have hpoly : 2 * (1 + 2 * A * (10 * n ^ 3) ^ 11) ≤ Real.exp M * n ^ M := by
        calc 2 * (1 + 2 * A * (10 * n ^ 3) ^ 11) = 2 + 2 * (2 * A * 10 ^ 11) * n ^ 33 := by ring
          _ ≤ 2 * n ^ 33 + 2 * (2 * A * 10 ^ 11) * n ^ 33 := by linarith
          _ = (2 * (1 + 2 * A * 10 ^ 11)) * n ^ 33 := by ring
          _ ≤ Real.exp M * n ^ M := mul_le_mul hE1 hnpow (by positivity) hexpM0.le
      calc 2 * Real.exp ((2 * (M : ℝ) + 12) * t) * (1 + 2 * A * (10 * n ^ 3) ^ 11)
          = Real.exp ((2 * (M : ℝ) + 12) * t) * (2 * (1 + 2 * A * (10 * n ^ 3) ^ 11)) := by ring
        _ ≤ Real.exp ((2 * (M : ℝ) + 12) * t)
            * Real.exp ((2 * (M : ℝ) + 12) * t' - (2 * (M : ℝ) + 12) * t) := by
            gcongr; exact hpoly.trans hgrow
        _ = Real.exp ((2 * (M : ℝ) + 12) * t') := by rw [← Real.exp_add]; ring_nf
    · -- `2√2 A (W₂/W₁)² Λ³ √R₁ ≤ R₂`
      have hsq2 : Real.sqrt 2 ≤ 2 := by
        rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq]; norm_num]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hsq20 := Real.sqrt_nonneg 2
      have hq : (Real.exp (n * t') / Real.exp ((i : ℝ) * t)) ^ 2 ≤ Real.exp (6 * t') := by
        rw [← Real.exp_sub, sq, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      have hR : Real.sqrt (Real.exp ((2 * (M : ℝ) + 12) * t))
          ≤ Real.exp ((2 * (M : ℝ) + 12) * t' / 2) := by
        have : Real.exp ((2 * (M : ℝ) + 12) * t)
            = Real.exp ((2 * (M : ℝ) + 12) * t / 2) ^ 2 := by
          rw [sq, ← Real.exp_add]; ring_nf
        rw [this, Real.sqrt_sq (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (by linarith)
      have hcoef : 2 * Real.sqrt 2 * A * (10 * n ^ 3) ^ 3 ≤ Real.exp ((M : ℝ) * t') := by
        calc 2 * Real.sqrt 2 * A * (10 * n ^ 3) ^ 3 = (2 * Real.sqrt 2) * 1000 * A * n ^ 9 := by
              ring
          _ ≤ 4 * 1000 * A * n ^ 9 := by gcongr; linarith
          _ = (4000 * A) * n ^ 9 := by ring
          _ ≤ Real.exp M * n ^ M := mul_le_mul hE2 hnpow9 (by positivity) hexpM0.le
          _ = Real.exp ((M : ℝ) * (1 + Real.log n)) := hexpn.symm
          _ ≤ Real.exp ((M : ℝ) * t') :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog1 hM0)
      calc 2 * Real.sqrt 2 * A * (Real.exp (n * t') / Real.exp ((i : ℝ) * t)) ^ 2
            * (10 * n ^ 3) ^ 3 * Real.sqrt (Real.exp ((2 * (M : ℝ) + 12) * t))
          = (2 * Real.sqrt 2 * A * (10 * n ^ 3) ^ 3)
            * (Real.exp (n * t') / Real.exp ((i : ℝ) * t)) ^ 2
            * Real.sqrt (Real.exp ((2 * (M : ℝ) + 12) * t)) := by ring
        _ ≤ Real.exp ((M : ℝ) * t') * Real.exp (6 * t')
            * Real.exp ((2 * (M : ℝ) + 12) * t' / 2) := by gcongr
        _ = Real.exp ((2 * (M : ℝ) + 12) * t') := by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact hseedcase 1 le_rfl (by omega)
  | succ i hi ih =>
    by_cases h4 : 4 * (i + 1) ≤ 2 * M + 12
    · exact hseedcase (i + 1) (by omega) h4
    · exact hstepcase i hi ih (by omega)

/-! ### eq:endpoint -/

set_option maxHeartbeats 1000000 in
/-- **eq:endpoint** at a good fibre (end of its proof): there is `C` (depending only on the constants
`c`) with `I([-v,v]) ≤ C v^{2/3} exp(C Φ(log(1/v)))` for `0 < v ≤ 1`. -/
theorem endpoint_fibre (c : LConsts) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (k : ℝ) (I S : Measure ℝ) (_F : LFibre c H k I S), I univ = ENNReal.ofReal c.ι →
      ∀ v : ℝ, 0 < v → v ≤ 1 →
      (I (Icc (-v) v)).toReal ≤ C * v ^ ((2 : ℝ) / 3) * Real.exp (C * Phi (Real.log (1 / v))) := by
  obtain ⟨K, hK12, hseq⟩ := endpoint_seq c
  have hι := c.ι_pos
  have hCW := c.CW_pos
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = c.ι * Real.exp (1 + 2 * (K : ℝ) / 3) := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, C₂ = 4 * (K : ℝ) + 18 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (1 + c.CW) ^ 2 := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  refine ⟨max (max Q C₁) C₂, le_max_of_le_left (le_max_of_le_left hQ0), ?_⟩
  intro H _ _ _ k I S F hI v hv hv1
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (1 / v) := ⟨_, rfl⟩
  rw [← hL]
  have hL0 : 0 ≤ L := by rw [hL]; exact Real.log_nonneg (by rw [le_div_iff₀ hv]; linarith)
  have hvL : v = Real.exp (-L) := by
    rw [hL, one_div, Real.log_inv, neg_neg, Real.exp_log hv]
  have hvpow : v ^ ((2 : ℝ) / 3) = Real.exp (-(2 / 3) * L) := by
    rw [Real.rpow_def_of_pos hv]
    conv_lhs => rw [hvL]
    rw [Real.log_exp]; ring_nf
  have hΦ0 : 0 ≤ Phi L := Phi_nonneg L
  have hI2 : (I (Icc (-v) v)).toReal ≤ c.ι := by
    rw [F.I_Icc, ← F.norm_x_sq hI]
    exact pow_le_pow_left₀ (norm_nonneg _) (F.norm_P_apply_le _ measurableSet_Icc _) 2
  have hfinal : ∀ C' C'' : ℝ, 0 ≤ C' → C' ≤ max (max Q C₁) C₂ → C'' ≤ max (max Q C₁) C₂ →
      (I (Icc (-v) v)).toReal ≤ C' * v ^ ((2 : ℝ) / 3) * Real.exp (C'' * Phi L) →
      (I (Icc (-v) v)).toReal
        ≤ max (max Q C₁) C₂ * v ^ ((2 : ℝ) / 3) * Real.exp (max (max Q C₁) C₂ * Phi L) := by
    intro C' C'' h0 h1 h2 h
    refine h.trans ?_
    have h3 : C'' * Phi L ≤ max (max Q C₁) C₂ * Phi L := mul_le_mul_of_nonneg_right h2 hΦ0
    gcongr
  have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2) ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsq20 := Real.sqrt_nonneg 2
  by_cases hsmall : L < 3 / 2 + K
  · -- `v` not small: `I ≤ ι`
    apply hfinal C₁ 0 hC₁0 (le_max_of_le_left (le_max_right _ _))
      (le_max_of_le_left (le_max_of_le_left hQ0))
    rw [zero_mul, Real.exp_zero, mul_one, hvpow, hC₁, mul_assoc, ← Real.exp_add]
    refine hI2.trans ?_
    have : 0 ≤ 1 + 2 * (K : ℝ) / 3 + -(2 / 3) * L := by linarith
    have := Real.one_le_exp this
    nlinarith
  · push_neg at hsmall
    have hex : ∃ n : ℕ, L < 3 / 2 * ((n : ℝ) * tt n) + (K : ℝ) * tt n := by
      refine ⟨⌈L⌉₊ + 1, ?_⟩
      have h1 : L < ((⌈L⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil L]
      have h2 := one_le_tt (show 1 ≤ ⌈L⌉₊ + 1 by omega)
      have h3 : ((⌈L⌉₊ + 1 : ℕ) : ℝ) ≤ ((⌈L⌉₊ + 1 : ℕ) : ℝ) * tt (⌈L⌉₊ + 1) :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) h2
      have h4 : 0 ≤ (K : ℝ) * tt (⌈L⌉₊ + 1) := mul_nonneg (Nat.cast_nonneg _) (tt_nonneg _)
      linarith
    classical
    have hmspec := Nat.find_spec hex
    have hmin : ∀ j < Nat.find hex, ¬ (L < 3 / 2 * ((j : ℝ) * tt j) + (K : ℝ) * tt j) :=
      fun j hj => Nat.find_min hex hj
    generalize Nat.find hex = m at hmspec hmin
    have hm0 : m ≠ 0 := by
      rintro rfl; simp [tt_zero] at hmspec; linarith
    have hm1 : m ≠ 1 := by
      rintro rfl; rw [tt_one] at hmspec; push_cast at hmspec; linarith
    obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
    have hi : 1 ≤ i := by omega
    have hile := hmin i (by omega)
    push_neg at hile
    obtain ⟨G, hG, hx, hc⟩ := hseq H k I S F hI i hi
    have ht1 := one_le_tt hi
    have hadiff := att_succ_sub_le hi
    have htt4 := tt_succ_le hi
    obtain ⟨t, ht⟩ : ∃ t, t = tt i := ⟨_, rfl⟩
    obtain ⟨t', ht'⟩ : ∃ t', t' = tt (i + 1) := ⟨_, rfl⟩
    rw [← ht] at hile hx hc ht1 hadiff htt4
    rw [← ht'] at hmspec hadiff htt4
    push_cast at hmspec
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have ha0 : 0 ≤ (i : ℝ) * t := by positivity
    have hr0 : 0 ≤ (K : ℝ) * t := by positivity
    have hGx : ‖prodOp F.T G F.x‖ ≤ Real.exp (-((i : ℝ) * t) / 2) := by
      have h1 : (Real.exp ((i : ℝ) * t))⁻¹ = Real.exp (-((i : ℝ) * t) / 2) ^ 2 := by
        rw [← Real.exp_neg, sq, ← Real.exp_add]; ring_nf
      rw [h1] at hx
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).mp hx
    have hcv : c.CW * (cost G : ℝ) * v ≤ c.CW * Real.exp (-((i : ℝ) * t) / 2) := by
      have h1 : (cost G : ℝ) * v ≤ Real.exp (-((i : ℝ) * t) / 2) := by
        calc (cost G : ℝ) * v
            ≤ Real.exp ((i : ℝ) * t) * Real.exp ((K : ℝ) * t) * Real.exp (-L) := by
              rw [← hvL]; gcongr
          _ = Real.exp ((i : ℝ) * t + (K : ℝ) * t - L) := by
              rw [← Real.exp_add, ← Real.exp_add]; ring_nf
          _ ≤ Real.exp (-((i : ℝ) * t) / 2) := Real.exp_le_exp.mpr (by linarith)
      calc c.CW * (cost G : ℝ) * v = c.CW * ((cost G : ℝ) * v) := by ring
        _ ≤ c.CW * Real.exp (-((i : ℝ) * t) / 2) := by gcongr
    have hEx := F.E_x_le v hv G hG
    have hE : ‖F.E v F.x‖ ≤ (1 + c.CW) * Real.exp (-((i : ℝ) * t) / 2) := by
      linarith
    have hE2 : ‖F.E v F.x‖ ^ 2 ≤ Q * Real.exp (-((i : ℝ) * t)) := by
      calc ‖F.E v F.x‖ ^ 2 ≤ ((1 + c.CW) * Real.exp (-((i : ℝ) * t) / 2)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hE 2
        _ = (1 + c.CW) ^ 2 * Real.exp (-((i : ℝ) * t)) := by
            rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; ring_nf
        _ = Q * Real.exp (-((i : ℝ) * t)) := by rw [hQ]
    have hexp1 : Real.exp (-((i : ℝ) * t))
        ≤ v ^ ((2 : ℝ) / 3) * Real.exp ((2 / 3 * (K : ℝ) + 3) * t') := by
      rw [hvpow, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    have htΦ : t' ≤ 6 * Phi L := by
      have ha : (i : ℝ) * t ≤ L := by linarith
      have hiL : (i : ℝ) ≤ L := (le_mul_of_one_le_right (Nat.cast_nonneg _) ht1).trans ha
      have hL1 : 1 ≤ L := hi1.trans hiL
      have hlog2L : 1 ≤ Real.log (2 + L) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        have := Real.exp_one_lt_d9; linarith
      have hlogi : Real.log i ≤ Real.log (2 + L) := Real.log_le_log (by positivity) (by linarith)
      have hlogi0 := log_nat_nonneg i
      have h1 : 1 + Real.log i ≤ 2 * Real.log (2 + L) := by linarith
      have h2 : t ^ 2 ≤ 2 * (L * Real.log (2 + L)) := by
        have : t ^ 2 = ((i : ℝ) * t) * (1 + Real.log i) := by rw [ht, tt]; ring
        rw [this]
        calc ((i : ℝ) * t) * (1 + Real.log i) ≤ L * (2 * Real.log (2 + L)) :=
              mul_le_mul ha h1 (by linarith) (by linarith)
          _ = 2 * (L * Real.log (2 + L)) := by ring
      have h3 : t ≤ Real.sqrt 2 * Phi L := by
        rw [Phi, ← Real.sqrt_mul (by norm_num)]
        exact Real.le_sqrt_of_sq_le h2
      nlinarith [mul_nonneg (sub_nonneg.mpr hsq2) hΦ0]
    apply hfinal Q C₂ hQ0 (le_max_of_le_left (le_max_left _ _)) (le_max_right _ _)
    rw [F.I_Icc]
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    have hfin : (2 / 3 * (K : ℝ) + 3) * t' ≤ C₂ * Phi L := by
      calc (2 / 3 * (K : ℝ) + 3) * t' ≤ (2 / 3 * (K : ℝ) + 3) * (6 * Phi L) :=
            mul_le_mul_of_nonneg_left htΦ (by positivity)
        _ = C₂ * Phi L := by rw [hC₂]; ring
    calc ‖F.E v F.x‖ ^ 2 ≤ Q * Real.exp (-((i : ℝ) * t)) := hE2
      _ ≤ Q * (v ^ ((2 : ℝ) / 3) * Real.exp ((2 / 3 * (K : ℝ) + 3) * t')) := by gcongr
      _ ≤ Q * (v ^ ((2 : ℝ) / 3) * Real.exp (C₂ * Phi L)) := by gcongr
      _ = Q * v ^ ((2 : ℝ) / 3) * Real.exp (C₂ * Phi L) := by ring

/-- **thm:current, endpoint bound eq:endpoint**: there is `C_d` (depending only
on the constants `c`) such that for every `k` and `0 < v ≤ e⁻¹`,
`I_k([-v,v]) ≤ C_d v^{2/3} exp(C_d √(log(1/v) log(2 + log(1/v))))`. -/
theorem endpoint (c : LConsts) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : LChain c H) (k v : ℝ), 0 < v → v ≤ Real.exp (-1) →
      (X.I k (Icc (-v) v)).toReal
        ≤ C * v ^ ((2 : ℝ) / 3) * Real.exp (C * Phi (Real.log (1 / v))) := by
  obtain ⟨C₀, hC₀, hfib⟩ := endpoint_fibre c
  refine ⟨2 * C₀, by positivity, ?_⟩
  intro H _ _ _ X k v hv hve
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he2 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  have hv2 : 0 < 2 * v := by linarith
  have hv21 : 2 * v ≤ 1 := by linarith
  have hL : 0 ≤ Real.log (1 / (2 * v)) :=
    Real.log_nonneg (by rw [le_div_iff₀ hv2]; linarith)
  have hLL : Real.log (1 / (2 * v)) ≤ Real.log (1 / v) :=
    Real.log_le_log (by positivity) (one_div_le_one_div_of_le hv (by linarith))
  have hΦ : Phi (Real.log (1 / (2 * v))) ≤ Phi (Real.log (1 / v)) := Phi_mono hL hLL
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = C₀ * 2 ^ ((2 : ℝ) / 3) * v ^ ((2 : ℝ) / 3)
      * Real.exp (C₀ * Phi (Real.log (1 / v))) := ⟨_, rfl⟩
  have hg0 : 0 ≤ g := by rw [hg]; positivity
  have hae : ∀ᵐ k', X.I k' (Ioo (-(2 * v)) (2 * v)) ≤ ENNReal.ofReal g := by
    filter_upwards [X.ae_good] with k' hk'
    have h1 := hfib H k' (X.I k') (X.S k') (X.fib k' hk') (X.I_univ k') (2 * v) hv2 hv21
    have h1' : (X.I k' (Icc (-(2 * v)) (2 * v))).toReal ≤ g := by
      refine h1.trans ?_
      rw [hg, Real.mul_rpow (by norm_num) hv.le]
      have : C₀ * Phi (Real.log (1 / (2 * v))) ≤ C₀ * Phi (Real.log (1 / v)) :=
        mul_le_mul_of_nonneg_left hΦ hC₀
      have h2 := Real.exp_le_exp.mpr this
      have h3 : 0 ≤ C₀ * (2 ^ ((2 : ℝ) / 3) * v ^ ((2 : ℝ) / 3)) := by positivity
      calc C₀ * (2 ^ ((2 : ℝ) / 3) * v ^ ((2 : ℝ) / 3))
            * Real.exp (C₀ * Phi (Real.log (1 / (2 * v))))
          ≤ C₀ * (2 ^ ((2 : ℝ) / 3) * v ^ ((2 : ℝ) / 3))
            * Real.exp (C₀ * Phi (Real.log (1 / v))) := mul_le_mul_of_nonneg_left h2 h3
        _ = C₀ * 2 ^ ((2 : ℝ) / 3) * v ^ ((2 : ℝ) / 3)
            * Real.exp (C₀ * Phi (Real.log (1 / v))) := by ring
    have hfin : X.I k' (Icc (-(2 * v)) (2 * v)) ≠ ⊤ :=
      ne_top_of_le_ne_top (b := X.I k' univ) (by rw [X.I_univ]; exact ENNReal.ofReal_ne_top)
        (measure_mono (subset_univ _))
    calc X.I k' (Ioo (-(2 * v)) (2 * v)) ≤ X.I k' (Icc (-(2 * v)) (2 * v)) :=
          measure_mono Ioo_subset_Icc_self
      _ ≤ ENNReal.ofReal g := (ENNReal.le_ofReal_iff_toReal_le hfin hg0).mpr h1'
  have hall := X.extend _ _ isOpen_Ioo hae k
  have hsub : Icc (-v) v ⊆ Ioo (-(2 * v)) (2 * v) := by
    intro x hx; constructor <;> linarith [hx.1, hx.2]
  have h2 : X.I k (Icc (-v) v) ≤ ENNReal.ofReal g := (measure_mono hsub).trans hall
  have hΦ0 := Phi_nonneg (Real.log (1 / v))
  have h22 : (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ 2 := by
    calc (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  calc (X.I k (Icc (-v) v)).toReal ≤ g := ENNReal.toReal_le_of_le_ofReal hg0 h2
    _ ≤ 2 * C₀ * v ^ ((2 : ℝ) / 3) * Real.exp (2 * C₀ * Phi (Real.log (1 / v))) := by
        rw [hg]
        have h3 : C₀ * Phi (Real.log (1 / v)) ≤ 2 * C₀ * Phi (Real.log (1 / v)) := by
          nlinarith [mul_nonneg hC₀ hΦ0]
        have h4 : C₀ * 2 ^ ((2 : ℝ) / 3) ≤ 2 * C₀ := by nlinarith
        gcongr

end Kpz.LaxChain

/-! ### The chains of Part I -/

namespace Kpz

/-- **eq:endpoint** for a chain of Part I, through `Kpz.Chain.toL`. -/
theorem endpoint (c : Consts) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : Chain c H) (k v : ℝ), 0 < v → v ≤ Real.exp (-1) →
      (X.I k (Icc (-v) v)).toReal
        ≤ C * v ^ ((2 : ℝ) / 3) * Real.exp (C * Phi (Real.log (1 / v))) := by
  obtain ⟨C, hC0, hC⟩ := LaxChain.endpoint (LaxChain.toL c)
  exact ⟨C, hC0, fun H _ _ _ X => hC H X.toL⟩

end Kpz
