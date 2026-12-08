import Kpz.LaxChain.Spreading
import Kpz.LaxChain.Floor

/-!
# thm:freq-moments(iv) and eq:departure-lower

For an `LChain` (thm:lax-family), with the floor constant `b = (2/3)^{3/2}Γ√κ/σ²` of
eq:lf-floor (`b = b_d` for Part I):

* `Phi_two_mul`, `Phi_sq_ge`, `Phi_little_o`: `Φ(2L) ≤ 2Φ(L)`, `Φ(L)² ≥ L/2`, `Φ(L) = o(L)`.
* `freq_moments_iv_sharp`, `freq_moments_iv` (thm:freq-moments(iv), first claim): there is `A`
  such that for every `η > 0`, `∫_{|ω| < h_k} |ω| dS_k ≥ (b - η) ε` for small `D_k > 0`, where
  `ε = D_k^{3/2}` and `h_k = ε e^{AΦ(log(1/D_k))}`; with `η = b/2` this is the claim as stated.
* `departure_lower` (eq:departure-lower, in the proof of thm:spatial): for `t = e^τ` large and
  `k ∈ [κ_t, 2κ_t]`, `κ_t = ½ t^{-2/3} e^{-(2/3)AΦ(log t)}`,
  `1 - C(k,t) = ∫ (1 - cos ωt) dS_k ≥ (43/384) b² t² D_k³`
  (the manuscript has `11/96 = 44/384`, from `cos y ≤ 1 - y²/2 + y⁴/24`; we use Mathlib's
  `|cos y - (1 - y²/2)| ≤ (5/96)|y|⁴` instead). `Kpz.departure_lower` is the case of a chain
  of Part I.
-/

set_option linter.unusedSectionVars false

noncomputable section

open Real MeasureTheory Set Filter
open scoped ENNReal

namespace Kpz

/-! ### Elementary facts about `Φ` -/

/-- `Φ(2L) ≤ 2Φ(L)` (the case `λ = 2` of `Φ(λL) ≤ λΦ(L)`, proof of thm:freq-moments). -/
lemma Phi_two_mul {L : ℝ} (hL : 0 ≤ L) : Phi (2 * L) ≤ 2 * Phi L := by
  unfold Phi
  have h1 : Real.log (2 + 2 * L) ≤ 2 * Real.log (2 + L) := by
    rw [← Real.log_rpow (by linarith)]
    apply Real.log_le_log (by linarith)
    rw [show ((2 : ℝ) + L) ^ (2 : ℝ) = (2 + L) ^ 2 by norm_cast]
    nlinarith
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have h2 : 2 * Real.sqrt (L * Real.log (2 + L)) = Real.sqrt (4 * (L * Real.log (2 + L))) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) (L * Real.log (2 + L)), h4]
  rw [h2]
  apply Real.sqrt_le_sqrt
  nlinarith

lemma Phi_sq {L : ℝ} (hL : 0 ≤ L) : Phi L ^ 2 = L * Real.log (2 + L) := by
  unfold Phi
  exact Real.sq_sqrt (mul_nonneg hL (Real.log_nonneg (by linarith)))

/-- `Φ(L)² ≥ L/2` for `L ≥ 0`. -/
lemma Phi_sq_ge {L : ℝ} (hL : 0 ≤ L) : L / 2 ≤ Phi L ^ 2 := by
  rw [Phi_sq hL]
  have h1 : Real.log 2 ≤ Real.log (2 + L) := Real.log_le_log (by norm_num) (by linarith)
  have h2 := Real.log_two_gt_d9
  nlinarith

/-- `Φ(L) ≥ M` once `L ≥ 2M²`. -/
lemma Phi_ge {L M : ℝ} (hM : 0 ≤ M) (hL : 2 * M ^ 2 ≤ L) : M ≤ Phi L := by
  have h1 := Phi_sq_ge (L := L) (by nlinarith)
  have h2 : M ^ 2 ≤ Phi L ^ 2 := by linarith
  exact (pow_le_pow_iff_left₀ hM (Phi_nonneg L) (by norm_num)).mp h2

lemma log_le_two_sqrt {y : ℝ} (hy : 0 < y) : Real.log y ≤ 2 * Real.sqrt y := by
  have h1 : Real.log (Real.sqrt y) ≤ Real.sqrt y - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy)
  rw [Real.log_sqrt hy.le] at h1
  linarith

/-- `Φ(L) = o(L)`: for every `ε > 0`, `Φ(L) ≤ εL` for large `L`. -/
lemma Phi_little_o {ε : ℝ} (hε : 0 < ε) : ∃ L₀ : ℝ, ∀ L, L₀ ≤ L → Phi L ≤ ε * L := by
  refine ⟨max 2 (8 / ε ^ 4), fun L hL => ?_⟩
  have hL2 : 2 ≤ L := le_of_max_le_left hL
  have hL8 : 8 / ε ^ 4 ≤ L := le_of_max_le_right hL
  have hε4 : 0 < ε ^ 4 := by positivity
  have h8 : 8 ≤ ε ^ 4 * L := by rwa [div_le_iff₀ hε4, mul_comm] at hL8
  -- `log(2+L) ≤ 2√(2+L) ≤ ε² L`
  have h1 := log_le_two_sqrt (y := 2 + L) (by linarith)
  have h2 : 2 * Real.sqrt (2 + L) ≤ ε ^ 2 * L := by
    have hs : Real.sqrt (2 + L) ^ 2 = 2 + L := Real.sq_sqrt (by linarith)
    have hsq : (2 * Real.sqrt (2 + L)) ^ 2 ≤ (ε ^ 2 * L) ^ 2 := by
      have : (ε ^ 2 * L) ^ 2 = ε ^ 4 * L * L := by ring
      rw [this, mul_pow, hs]
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp hsq
  have h3 : Phi L ^ 2 ≤ (ε * L) ^ 2 := by
    rw [Phi_sq (by linarith)]
    have : (ε * L) ^ 2 = L * (ε ^ 2 * L) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (by linarith)
  exact (pow_le_pow_iff_left₀ (Phi_nonneg L) (by positivity) (by norm_num)).mp h3

lemma sqrt_exp (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x / 2) := by
  rw [show Real.exp x = Real.exp (x / 2) ^ 2 by rw [← Real.exp_nat_mul]; ring_nf]
  exact Real.sqrt_sq (Real.exp_pos _).le

lemma exp_neg_le_inv {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp x])

/-! ### The cosine and the wavevector window -/

/-- `1 - cos y ≥ (43/96) y²` for `|y| ≤ 1` (from `Real.cos_bound`). -/
lemma one_sub_cos_ge {y : ℝ} (hy : |y| ≤ 1) : 43 / 96 * y ^ 2 ≤ 1 - Real.cos y := by
  have h := Real.cos_bound hy
  have h1 : Real.cos y - (1 - y ^ 2 / 2) ≤ |y| ^ 4 * (5 / 96) := (le_abs_self _).trans h
  have h2 : |y| ^ 4 ≤ y ^ 2 := by
    rw [show |y| ^ 4 = |y| ^ 2 * |y| ^ 2 by ring, sq_abs]
    have : y ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg y]
    nlinarith [sq_nonneg y]
  nlinarith

/-- Jordan: `D_k ≥ (2/π) k` for `0 ≤ k ≤ π`. -/
lemma Dk_ge_jordan {k : ℝ} (h0 : 0 ≤ k) (hk : k ≤ π) : 2 / π * k ≤ Dk k := by
  unfold Dk
  have h := Real.mul_le_sin (x := k / 2) (by linarith) (by linarith)
  have h2 : 0 ≤ Real.sin (k / 2) := le_trans (by positivity) h
  rw [abs_of_nonneg h2]
  linarith

/-- Cauchy–Schwarz for a probability measure: `(∫_B |ω| dμ)² ≤ ∫_B ω² dμ`. -/
lemma sq_setIntegral_abs_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsq : Integrable (fun ω : ℝ => ω ^ 2) μ) (habs : Integrable (fun ω : ℝ => |ω|) μ)
    (B : Set ℝ) (hB : MeasurableSet B) :
    (∫ ω in B, |ω| ∂μ) ^ 2 ≤ ∫ ω in B, ω ^ 2 ∂μ := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ ω in B, |ω| ∂μ := ⟨_, rfl⟩
  rw [← hm]
  have h0 : 0 ≤ ∫ ω in B, (|ω| - m) ^ 2 ∂μ := setIntegral_nonneg hB (fun _ _ => sq_nonneg _)
  have hexp : ∫ ω in B, (|ω| - m) ^ 2 ∂μ
      = ∫ ω in B, ω ^ 2 ∂μ - 2 * m * m + m ^ 2 * (μ B).toReal := by
    have hpt : (fun ω : ℝ => (|ω| - m) ^ 2) = fun ω => (ω ^ 2 - 2 * m * |ω|) + m ^ 2 := by
      funext ω; rw [sub_sq, sq_abs]; ring
    have i1 : IntegrableOn (fun ω : ℝ => ω ^ 2 - 2 * m * |ω|) B μ :=
      hsq.integrableOn.sub (habs.integrableOn.const_mul _)
    have e1 : ∫ ω in B, (ω ^ 2 - 2 * m * |ω|) + m ^ 2 ∂μ
        = ∫ ω in B, (ω ^ 2 - 2 * m * |ω|) ∂μ + ∫ _ in B, m ^ 2 ∂μ :=
      integral_add i1 (integrable_const _)
    have e2 : ∫ ω in B, (ω ^ 2 - 2 * m * |ω|) ∂μ
        = ∫ ω in B, ω ^ 2 ∂μ - ∫ ω in B, 2 * m * |ω| ∂μ :=
      integral_sub hsq.integrableOn (habs.integrableOn.const_mul _)
    have e3 : ∫ _ in B, m ^ 2 ∂μ = m ^ 2 * (μ B).toReal := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
    rw [hpt, e1, e2, e3, integral_const_mul, ← hm]
  have h1 : (μ B).toReal ≤ 1 := by
    have := prob_le_one (μ := μ) (s := B)
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using this)
  have h2 : m ^ 2 * (μ B).toReal ≤ m ^ 2 := mul_le_of_le_one_right (sq_nonneg m) h1
  nlinarith

/-- The wavevector window of the lower bound: `κ_τ = ½ e^{-(2/3)τ - (2/3)AΦ(τ)}`
(proof of thm:spatial, with `t = e^τ`). -/
def kap (A τ : ℝ) : ℝ := Real.exp (-(2 / 3) * τ - 2 / 3 * A * Phi τ) / 2

end Kpz

set_option linter.unusedSectionVars false

noncomputable section

open Real MeasureTheory Set Filter
open scoped ENNReal

namespace Kpz.LaxChain

/-! ### thm:freq-moments(iv) -/

/-- **thm:freq-moments(iv)**, first claim, in the sharp form used in its proof: there is `A ≥ 0` such that for every `η > 0` there is `D₀ > 0` with
`∫_{|ω| < h_k} |ω| dS_k ≥ (b - η) D_k^{3/2}` whenever `0 < D_k ≤ D₀`, where
`h_k = D_k^{3/2} e^{AΦ(log(1/D_k))}`. (`D_k^{3/2}` is written `√D_k³`.) -/
theorem freq_moments_iv_sharp (c : LConsts) : ∃ A : ℝ, 0 ≤ A ∧ ∀ η : ℝ, 0 < η →
    ∃ D₀ : ℝ, 0 < D₀ ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : LChain c H) (k : ℝ), 0 < Dk k → Dk k ≤ D₀ →
      (c.bL - η) * Real.sqrt (Dk k) ^ 3 ≤
        ∫ ω in {ω : ℝ | |ω| < Real.sqrt (Dk k) ^ 3 *
          Real.exp (A * Phi (Real.log (1 / Dk k)))}, |ω| ∂(X.S k) := by
  obtain ⟨Cf, hCf, htail⟩ := first_tail c
  obtain ⟨b, hb⟩ : ∃ b, b = c.bL := ⟨_, rfl⟩
  obtain ⟨D₁, hD₁, C₁, hC₁0, hfloorD⟩ := floor_D c
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 6 * Cf + 3 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; linarith
  refine ⟨A, hA0, fun η hη => ?_⟩
  obtain ⟨Lo, hLo⟩ := Phi_little_o (ε := 1 / (A + 1)) (by positivity)
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : ℝ,
      L₀ = max (max 400 (4 * C₁ / η)) (max (2 * (2 * Cf / η) ^ 2) (max Lo (1 / D₁))) := ⟨_, rfl⟩
  have hL400 : 400 ≤ L₀ := by rw [hL₀]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hL8 : 4 * C₁ / η ≤ L₀ := by rw [hL₀]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hL2 : 2 * (2 * Cf / η) ^ 2 ≤ L₀ := by
    rw [hL₀]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hLo' : Lo ≤ L₀ := by
    rw [hL₀]; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hLD : 1 / D₁ ≤ L₀ := by
    rw [hL₀]; exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨Real.exp (-L₀), Real.exp_pos _, ?_⟩
  intro H _ _ _ X k hD0 hD1
  haveI := X.S_prob k
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (1 / Dk k) := ⟨_, rfl⟩
  rw [← hb, ← hL]
  have hDL : Dk k = Real.exp (-L) := by
    rw [hL, one_div, Real.log_inv, neg_neg, Real.exp_log hD0]
  have hLL₀ : L₀ ≤ L := by
    rw [hDL] at hD1
    have := Real.exp_le_exp.mp hD1
    linarith
  have hL0 : 0 ≤ L := by linarith
  have hΦ0 := Phi_nonneg L
  -- `√D³ = e^{-3L/2}`, `D² = e^{-2L}`
  have hsq : Real.sqrt (Dk k) ^ 3 = Real.exp (-(3 / 2) * L) := by
    rw [hDL, sqrt_exp, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hD2 : Dk k ^ 2 = Real.exp (-(3 / 2) * L) * Real.exp (-L / 2) := by
    rw [hDL, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  obtain ⟨ε, hε⟩ : ∃ ε, ε = Real.exp (-(3 / 2) * L) := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ Real.exp_pos _
  rw [hsq, ← hε]
  -- the cutoff `h = e^{-ℓ}` with `ℓ = 3L/2 - AΦ(L) ≥ 1`
  have hΦo : Phi L ≤ 1 / (A + 1) * L := hLo L (hLo'.trans hLL₀)
  have hAΦ : A * Phi L ≤ L := by
    have h1 : A * Phi L ≤ A * (1 / (A + 1) * L) := mul_le_mul_of_nonneg_left hΦo hA0
    have h2 : A * (1 / (A + 1) * L) = A / (A + 1) * L := by ring
    have h3 : A / (A + 1) * L ≤ L :=
      mul_le_of_le_one_left hL0 (by rw [div_le_one (by linarith)]; linarith)
    linarith
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = 3 / 2 * L - A * Phi L := ⟨_, rfl⟩
  have hℓ1 : 1 ≤ ℓ := by rw [hℓ]; linarith
  have hcut : ε * Real.exp (A * Phi L) = Real.exp (-ℓ) := by
    rw [hε, ← Real.exp_add, hℓ]; congr 1; ring
  rw [hcut]
  -- the tail above `e^{-ℓ}`
  have ht := htail H X k ℓ hℓ1
  have hΦℓ : Phi ℓ ≤ 2 * Phi L :=
    (Phi_mono (by linarith) (by have := mul_nonneg hA0 hΦ0; rw [hℓ]; linarith)).trans
      (Phi_two_mul hL0)
  have htail' : ∫ ω in {ω | Real.exp (-ℓ) ≤ |ω|}, |ω| ∂(X.S k) ≤ Cf * ε * Real.exp (-Phi L) := by
    refine ht.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hΦℓ hCf
    have h2 : ℓ / 3 = L / 2 - (2 * Cf + 1) * Phi L := by rw [hℓ, hA]; ring
    calc Cf * Dk k ^ 2 * Real.exp (ℓ / 3 + Cf * Phi ℓ)
        = Cf * Real.exp (-(3 / 2) * L + -L / 2 + (ℓ / 3 + Cf * Phi ℓ)) := by
          rw [hD2]; simp only [Real.exp_add]; ring
      _ ≤ Cf * Real.exp (-(3 / 2) * L + -Phi L) := by
          apply mul_le_mul_of_nonneg_left _ hCf
          apply Real.exp_le_exp.mpr
          rw [h2]
          linarith
      _ = Cf * ε * Real.exp (-Phi L) := by rw [hε, Real.exp_add]; ring
  have hsmall2 : Cf * Real.exp (-Phi L) ≤ η / 2 := by
    have h1 : 2 * Cf / η ≤ Phi L := Phi_ge (by positivity) (hL2.trans hLL₀)
    have h2 : Phi L ≤ Real.exp (Phi L) := by linarith [Real.add_one_le_exp (Phi L)]
    have h3 : Cf ≤ η / 2 * Real.exp (Phi L) := by
      rw [div_le_iff₀ hη] at h1
      have := mul_le_mul_of_nonneg_left h2 hη.le
      linarith
    rw [Real.exp_neg]
    rw [mul_inv_le_iff₀ (Real.exp_pos _)]
    linarith
  -- the floor: `m_1 ≥ b ε - C₁ D²`
  have hfl : b * ε - C₁ * Dk k ^ 2 ≤ m1 (X.S k) := by
    have hu := hfloorD H X k hD0 (by
      rw [hDL]
      have h1 : Real.exp (-L) ≤ 1 / (1 + L) := exp_neg_le_inv hL0
      have h2 : 1 / D₁ ≤ L := hLD.trans hLL₀
      rw [div_le_iff₀ hD₁] at h2
      have h3 : 1 / (1 + L) ≤ D₁ := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith)
    rw [← hb, hsq, ← hε] at hu
    exact hu
  have hsmall1 : C₁ * Real.exp (-L / 2) ≤ η / 2 := by
    have h1 : Real.exp (-(L / 2)) ≤ 1 / (1 + L / 2) := exp_neg_le_inv (by linarith)
    have h2 : 4 * C₁ ≤ η * L := by
      rw [div_le_iff₀ hη] at hL8
      have := mul_le_mul_of_nonneg_left hLL₀ hη.le
      linarith
    have h3 : C₁ * (1 / (1 + L / 2)) ≤ η / 2 := by
      rw [mul_one_div, div_le_iff₀ (by linarith)]; nlinarith
    rw [neg_div]
    calc C₁ * Real.exp (-(L / 2)) ≤ C₁ * (1 / (1 + L / 2)) := mul_le_mul_of_nonneg_left h1 hC₁0
      _ ≤ η / 2 := h3
  -- combine
  have hint := integrable_abs_of_ward (X.I_univ k) (X.ward k)
  have hm : MeasurableSet {ω : ℝ | |ω| < Real.exp (-ℓ)} :=
    measurableSet_lt continuous_abs.measurable measurable_const
  have hsplit := integral_add_compl hm hint
  have hcomp : {ω : ℝ | |ω| < Real.exp (-ℓ)}ᶜ = {ω : ℝ | Real.exp (-ℓ) ≤ |ω|} := by
    ext ω; simp [not_lt]
  rw [hcomp] at hsplit
  unfold m1 at hfl
  rw [hD2] at hfl
  have e1 : C₁ * (ε * Real.exp (-L / 2)) ≤ ε * (η / 2) := by
    rw [show C₁ * (ε * Real.exp (-L / 2)) = ε * (C₁ * Real.exp (-L / 2)) by ring]
    exact mul_le_mul_of_nonneg_left hsmall1 hε0.le
  have e2 : Cf * ε * Real.exp (-Phi L) ≤ ε * (η / 2) := by
    rw [show Cf * ε * Real.exp (-Phi L) = ε * (Cf * Real.exp (-Phi L)) by ring]
    exact mul_le_mul_of_nonneg_left hsmall2 hε0.le
  rw [← hε] at hfl
  linarith

/-- **thm:freq-moments(iv)**, first claim: there are `A ≥ 0` and
`D₀ > 0` such that `∫_{|ω| < h_k} |ω| dS_k ≥ (b/2) D_k^{3/2}` whenever `0 < D_k ≤ D₀`, where
`h_k = D_k^{3/2} e^{AΦ(log(1/D_k))}`. -/
theorem freq_moments_iv (c : LConsts) : ∃ A D₀ : ℝ, 0 ≤ A ∧ 0 < D₀ ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : LChain c H) (k : ℝ), 0 < Dk k → Dk k ≤ D₀ →
      c.bL / 2 * Real.sqrt (Dk k) ^ 3 ≤
        ∫ ω in {ω : ℝ | |ω| < Real.sqrt (Dk k) ^ 3 *
          Real.exp (A * Phi (Real.log (1 / Dk k)))}, |ω| ∂(X.S k) := by
  obtain ⟨A, hA, h⟩ := freq_moments_iv_sharp c
  obtain ⟨D₀, hD₀, h'⟩ := h (c.bL / 2) (half_pos c.bL_pos)
  refine ⟨A, D₀, hA, hD₀, fun H _ _ _ X k hD0 hD1 => ?_⟩
  have := h' H X k hD0 hD1
  rwa [show c.bL - c.bL / 2 = c.bL / 2 by ring] at this

/-! ### eq:departure-lower -/

/-- **eq:departure-lower**: there are `A ≥ 0` and `τ₀` such that for `τ ≥ τ₀`,
`t = e^τ` and `κ_τ ≤ k ≤ 2κ_τ`,
`1 - C(k,t) = ∫ (1 - cos ωt) dS_k ≥ (43/384) b² t² D_k³`. -/
theorem departure_lower (c : LConsts) : ∃ A τ₀ : ℝ, 0 ≤ A ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : LChain c H) (τ : ℝ), τ₀ ≤ τ → ∀ k : ℝ, kap A τ ≤ k → k ≤ 2 * kap A τ →
      43 / 384 * c.bL ^ 2 * Real.exp (2 * τ) * Dk k ^ 3
        ≤ ∫ ω, (1 - Real.cos (ω * Real.exp τ)) ∂(X.S k) := by
  obtain ⟨A, D₀, hA0, hD₀, hfm⟩ := freq_moments_iv c
  obtain ⟨Lo, hLo⟩ := Phi_little_o (ε := 1 / (4 * A + 4)) (by positivity)
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀ : ℝ, τ₀ = max (max 18 (3 / (2 * D₀))) Lo := ⟨_, rfl⟩
  have h18 : 18 ≤ τ₀ := by rw [hτ₀]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hD₀τ : 3 / (2 * D₀) ≤ τ₀ := by rw [hτ₀]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hLoτ : Lo ≤ τ₀ := by rw [hτ₀]; exact le_max_right _ _
  refine ⟨A, τ₀, hA0, ?_⟩
  intro H _ _ _ X τ hτ k hk1 hk2
  haveI := X.S_prob k
  obtain ⟨b, hb⟩ : ∃ b, b = c.bL := ⟨_, rfl⟩
  rw [← hb]
  have hb0 : 0 < b := by rw [hb]; exact c.bL_pos
  have hΦ0 := Phi_nonneg τ
  have hAΦ0 : 0 ≤ A * Phi τ := mul_nonneg hA0 hΦ0
  -- the window
  obtain ⟨y, hy⟩ : ∃ y, y = -(2 / 3) * τ - 2 / 3 * A * Phi τ := ⟨_, rfl⟩
  have h2κ : 2 * kap A τ = Real.exp y := by rw [kap, hy]; ring
  have hκ0 : 0 < kap A τ := by unfold kap; positivity
  have hk0 : 0 < k := hκ0.trans_le hk1
  have hey : Real.exp y ≤ 1 / (1 + 2 / 3 * τ) := by
    have h1 : y ≤ -(2 / 3 * τ) := by rw [hy]; linarith
    exact (Real.exp_le_exp.mpr h1).trans (exp_neg_le_inv (by linarith))
  have hey1 : Real.exp y ≤ 1 :=
    hey.trans (by rw [div_le_one (by linarith)]; linarith)
  have heyD : Real.exp y ≤ D₀ := by
    refine hey.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have : 3 ≤ 2 * D₀ * τ := by
      have h1 := hD₀τ.trans hτ
      rw [div_le_iff₀ (by positivity)] at h1; linarith
    linarith
  have hk_le1 : k ≤ 1 := by linarith
  have hDlow : 2 / π * k ≤ Dk k := Dk_ge_jordan hk0.le (by linarith [Real.pi_gt_three])
  have hD0 : 0 < Dk k := lt_of_lt_of_le (by positivity) hDlow
  have hDup : Dk k ≤ k := by have := Dk_le_abs k; rwa [abs_of_pos hk0] at this
  have hDD₀ : Dk k ≤ D₀ := by linarith
  have hfm' := hfm H X k hD0 hDD₀
  rw [← hb] at hfm'
  -- the cutoff is at most `1/t`
  obtain ⟨h, hh⟩ : ∃ h, h = Real.sqrt (Dk k) ^ 3 * Real.exp (A * Phi (Real.log (1 / Dk k))) :=
    ⟨_, rfl⟩
  rw [← hh] at hfm'
  have hlog0 : 0 ≤ Real.log (1 / Dk k) :=
    Real.log_nonneg (by rw [le_div_iff₀ hD0]; linarith)
  have hlogτ : Real.log (1 / Dk k) ≤ τ := by
    have h1 : 1 / Dk k ≤ π * Real.exp (-y) := by
      have e1 : 1 / Dk k ≤ 1 / (2 / π * k) := one_div_le_one_div_of_le (by positivity) hDlow
      have e2 : 1 / (2 / π * k) ≤ 1 / (2 / π * kap A τ) :=
        one_div_le_one_div_of_le (by positivity) (by gcongr)
      have e3 : 1 / (2 / π * kap A τ) = π * Real.exp (-y) := by
        rw [Real.exp_neg, ← h2κ]; field_simp
      linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul Real.pi_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
    have hlogπ : Real.log π ≤ 3 := by
      have := Real.log_le_sub_one_of_pos Real.pi_pos
      linarith [Real.pi_le_four]
    have hΦo : Phi τ ≤ 1 / (4 * A + 4) * τ := hLo τ (hLoτ.trans hτ)
    have hAΦ : A * Phi τ ≤ τ / 4 := by
      have e1 : A * Phi τ ≤ A * (1 / (4 * A + 4) * τ) := mul_le_mul_of_nonneg_left hΦo hA0
      have e2 : A * (1 / (4 * A + 4)) ≤ 1 / 4 := by
        rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have e3 : A * (1 / (4 * A + 4) * τ) ≤ 1 / 4 * τ := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right e2 (by linarith)
      linarith
    rw [hy] at h2
    linarith
  have hΦlog : Phi (Real.log (1 / Dk k)) ≤ Phi τ := Phi_mono hlog0 hlogτ
  have hsqD : Real.sqrt (Dk k) ^ 3 ≤ Real.exp (-τ - A * Phi τ) := by
    have e1 : Real.sqrt (Dk k) ≤ Real.sqrt (Real.exp y) :=
      Real.sqrt_le_sqrt (by linarith)
    rw [sqrt_exp] at e1
    calc Real.sqrt (Dk k) ^ 3 ≤ Real.exp (y / 2) ^ 3 := by gcongr
      _ = Real.exp (-τ - A * Phi τ) := by rw [← Real.exp_nat_mul, hy]; congr 1; push_cast; ring
  have hht : h ≤ Real.exp (-τ) := by
    rw [hh]
    calc Real.sqrt (Dk k) ^ 3 * Real.exp (A * Phi (Real.log (1 / Dk k)))
        ≤ Real.exp (-τ - A * Phi τ) * Real.exp (A * Phi τ) := by
          gcongr
      _ = Real.exp (-τ) := by rw [← Real.exp_add]; congr 1; ring
  -- the integral
  obtain ⟨t, ht⟩ : ∃ t, t = Real.exp τ := ⟨_, rfl⟩
  rw [← ht]
  have ht0 : 0 < t := ht ▸ Real.exp_pos τ
  have hht1 : h * t ≤ 1 := by
    rw [ht]
    calc h * Real.exp τ ≤ Real.exp (-τ) * Real.exp τ := by gcongr
      _ = 1 := by rw [← Real.exp_add]; simp
  obtain ⟨B, hB⟩ : ∃ B : Set ℝ, B = {ω : ℝ | |ω| < h} := ⟨_, rfl⟩
  rw [← hB] at hfm'
  have hBm : MeasurableSet B := hB ▸ measurableSet_lt continuous_abs.measurable measurable_const
  have hf : Integrable (fun ω : ℝ => 1 - Real.cos (ω * t)) (X.S k) :=
    (integrable_const (2 : ℝ)).mono' (by fun_prop) (ae_of_all _ (fun ω => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [Real.cos_le_one (ω * t), Real.neg_one_le_cos (ω * t)]))
  have hsq := integrable_sq_of_ward (X.I_univ k) (X.ward k)
  have habs := integrable_abs_of_ward (X.I_univ k) (X.ward k)
  have s1 : ∫ ω in B, (1 - Real.cos (ω * t)) ∂(X.S k) ≤ ∫ ω, (1 - Real.cos (ω * t)) ∂(X.S k) :=
    setIntegral_le_integral hf (ae_of_all _ (fun ω => by
      simp only [Pi.zero_apply]; linarith [Real.cos_le_one (ω * t)]))
  have s2 : ∫ ω in B, 43 / 96 * t ^ 2 * ω ^ 2 ∂(X.S k)
      ≤ ∫ ω in B, (1 - Real.cos (ω * t)) ∂(X.S k) :=
    setIntegral_mono_on (hsq.const_mul _).integrableOn hf.integrableOn hBm (fun ω hω => by
      rw [hB] at hω
      have hω' : |ω| < h := hω
      have e1 : |ω * t| ≤ 1 := by
        rw [abs_mul, abs_of_pos ht0]
        calc |ω| * t ≤ h * t := by gcongr
          _ ≤ 1 := hht1
      have := one_sub_cos_ge e1
      rw [mul_pow] at this
      linarith)
  rw [integral_const_mul] at s2
  have s3 := sq_setIntegral_abs_le (X.S k) hsq habs B hBm
  have s4 : (b / 2 * Real.sqrt (Dk k) ^ 3) ^ 2 ≤ (∫ ω in B, |ω| ∂(X.S k)) ^ 2 := by
    have : 0 ≤ b / 2 * Real.sqrt (Dk k) ^ 3 := by positivity
    exact pow_le_pow_left₀ this hfm' 2
  have s5 : (b / 2 * Real.sqrt (Dk k) ^ 3) ^ 2 = b ^ 2 / 4 * Dk k ^ 3 := by
    rw [mul_pow, ← pow_mul, show 3 * 2 = 2 * 3 by rfl, pow_mul, Real.sq_sqrt hD0.le]; ring
  rw [s5] at s4
  have ht2 : 0 ≤ 43 / 96 * t ^ 2 := by positivity
  have s6 := mul_le_mul_of_nonneg_left (s4.trans s3) ht2
  have hexp2 : Real.exp (2 * τ) = t ^ 2 := by rw [ht, sq, ← Real.exp_add]; ring_nf
  rw [hexp2]
  have e : 43 / 384 * b ^ 2 * t ^ 2 * Dk k ^ 3 = 43 / 96 * t ^ 2 * (b ^ 2 / 4 * Dk k ^ 3) := by
    ring
  linarith

end Kpz.LaxChain

/-! ### The chains of Part I -/

namespace Kpz

/-- **eq:departure-lower** for a chain of Part I, with `b = b_d` (`bL_toL`). -/
theorem departure_lower (c : Consts) : ∃ A τ₀ : ℝ, 0 ≤ A ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : Chain c H) (τ : ℝ), τ₀ ≤ τ → ∀ k : ℝ, kap A τ ≤ k → k ≤ 2 * kap A τ →
      43 / 384 * bd c.d ^ 2 * Real.exp (2 * τ) * Dk k ^ 3
        ≤ ∫ ω, (1 - Real.cos (ω * Real.exp τ)) ∂(X.S k) := by
  obtain ⟨A, τ₀, hA, h⟩ := LaxChain.departure_lower (LaxChain.toL c)
  refine ⟨A, τ₀, hA, fun H _ _ _ X => ?_⟩
  have h1 := h H X.toL
  rw [LaxChain.bL_toL] at h1
  exact h1

end Kpz
