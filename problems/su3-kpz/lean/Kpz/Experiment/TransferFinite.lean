import Kpz.Experiment.TransferMoments
import Kpz.Experiment.TwoMeasLimit

/-!
# Size of the transferred charge in finite volume

The finite-volume clause of thm:transfer-moments (last paragraph of its proof): the statements
(i)-(iii) hold for the transfer `J_Λ(t)` on `Λ_N = [1-N, N]` whenever
`ℓ(Λ_N) = N ≥ v_LR t + 5 log(2+t)`, here with the explicit velocity `v_LR = 32` of
`twomeas_moments`.  The identity `E J(t)² = χ X₁(t)` of (i) is a statement about the infinite
chain and has no finite-volume counterpart; the bounds of (i) do.

* `finite_moment_close`: `|E J_Λ(t)^m - E J(t)^m| ≤ 2e · m! (2e‖q‖)^m` for `m ≤ 5`;
* `finite_core`: the two bounds of (i) in finite volume;
* `transfer_moments_finite`: (i), (ii) and the probability bound of (iii);
* `transfer_moment_exponent_finite`, `transfer_window_carries_variance_finite`,
  `transfer_window_prob_superpolynomial_finite`: the limits in (ii) and (iii) along any choice of
  admissible volumes `N(t)`.
-/
noncomputable section
open Matrix Finset MeasureTheory Filter
open scoped Topology NNReal Matrix.Norms.L2Operator
namespace Kpz.Experiment

open Kpz.Rows
open Kpz.Lax Kpz.Transport
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- The volumes of the finite-volume clause: `ℓ(Λ_N) = N ≥ 32 t + 5 log(2+t)`. -/
def Admissible (t : ℝ) (N : ℕ) : Prop := 32 * t + 5 * Real.log (2 + t) ≤ N

lemma Admissible.one_le {t : ℝ} {N : ℕ} (h : Admissible t N) (ht : 0 ≤ t) : 1 ≤ N := by
  have hl : 0 < Real.log (2 + t) := Real.log_pos (by linarith)
  have hN : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) h
  exact Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hN)

/-- Proof of thm:transfer-moments: `|E J_Λ(t)^m - E J(t)^m| ≤ C` for admissible volumes (`m ≤ 5`). -/
lemma finite_moment_close (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) {t : ℝ} (ht : 0 ≤ t)
    {N : ℕ} (hN : Admissible t N) {m : ℕ} (hm : m ≤ 5) :
    |∫ x, x ^ m ∂finiteTransferLaw hH N t -
        ∫ x, x ^ m ∂(transferLaw hH h0 htr t ht : Measure ℝ)| ≤
      2 * Real.exp 1 * m.factorial * (2 * Real.exp 1 * ‖q‖) ^ m := by
  refine (twomeas_moments hH h0 htr (hN.one_le ht) ht m).trans ?_
  have h2t : 0 < 2 + t := by linarith
  have hexp : Real.exp (32 * t - N) ≤ ((2 + t) ^ 5)⁻¹ := by
    have e : ((2 + t) ^ 5)⁻¹ = Real.exp (-(5 * Real.log (2 + t))) := by
      rw [Real.exp_neg, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
        Real.exp_log h2t]
    rw [e]
    exact Real.exp_le_exp.mpr (by unfold Admissible at hN; linarith)
  have hpow : (1 + t) ^ m ≤ (2 + t) ^ 5 :=
    (pow_le_pow_left₀ (by linarith) (by linarith) m).trans
      (pow_le_pow_right₀ (by linarith) hm)
  have hone : (1 + t) ^ m * Real.exp (32 * t - N) ≤ 1 := by
    calc (1 + t) ^ m * Real.exp (32 * t - N) ≤ (2 + t) ^ 5 * ((2 + t) ^ 5)⁻¹ :=
          mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  calc 2 * Real.exp 1 * m.factorial * (2 * Real.exp 1 * ‖q‖ * (1 + t)) ^ m * Real.exp (32 * t - N)
      = 2 * Real.exp 1 * m.factorial * (2 * Real.exp 1 * ‖q‖) ^ m *
          ((1 + t) ^ m * Real.exp (32 * t - N)) := by rw [mul_pow]; ring
    _ ≤ 2 * Real.exp 1 * m.factorial * (2 * Real.exp 1 * ‖q‖) ^ m * 1 :=
        mul_le_mul_of_nonneg_left hone (by positivity)
    _ = _ := mul_one _

/-- The two inputs of thm:transfer-moments in finite volume, with normalized constants. -/
theorem finite_core (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) :
    ∃ c2 C2 C4 t₀ : ℝ, 0 < c2 ∧ c2 ≤ 1 ∧ 0 ≤ C2 ∧ 1 ≤ C4 ∧ Real.exp 1 ≤ t₀ ∧
      ∀ (t : ℝ), t₀ ≤ t → ∀ N : ℕ, Admissible t N →
        c2 * t ^ ((2 : ℝ) / 3) * Real.exp (-C2 * Phi (Real.log t)) ≤
          ∫ x, x ^ 2 ∂finiteTransferLaw hH N t ∧
        ∫ x, x ^ 4 ∂finiteTransferLaw hH N t ≤
          C4 * t ^ ((4 : ℝ) / 3) * Real.exp (C4 * Phi (Real.log t)) := by
  obtain ⟨c2, C2, C4, t₀, hc2, hc21, hC2, hC4, ht₀, hcore⟩ := transfer_core hH h0 htr
  obtain ⟨T, hT1, hT⟩ := exp_Phi_le_rpow (a := C2) (η := (1 : ℝ) / 3) hC2 (by norm_num)
  obtain ⟨D2, hD2⟩ : ∃ D : ℝ, D = 2 * Real.exp 1 * (2 : ℕ).factorial * (2 * Real.exp 1 * ‖q‖) ^ 2 :=
    ⟨_, rfl⟩
  obtain ⟨D4, hD4⟩ : ∃ D : ℝ, D = 2 * Real.exp 1 * (4 : ℕ).factorial * (2 * Real.exp 1 * ‖q‖) ^ 4 :=
    ⟨_, rfl⟩
  have hD20 : 0 ≤ D2 := by rw [hD2]; positivity
  have hD40 : 0 ≤ D4 := by rw [hD4]; positivity
  refine ⟨c2 / 2, C2, C4 + D4, max (max t₀ T) ((2 * D2 / c2) ^ (3 : ℝ)), by positivity, by linarith,
    hC2, by linarith, (ht₀.trans (le_max_left _ _)).trans (le_max_left _ _), fun t htt N hN => ?_⟩
  have ht₀' : t₀ ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans htt)
  have hT' : T ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans htt)
  have ht1 : 1 ≤ t := hT1.trans hT'
  have ht0 : 0 < t := by linarith
  obtain ⟨-, -, -, h2, h4⟩ := hcore t ht0.le ht₀'
  have hc2' := finite_moment_close hH h0 htr ht0.le hN (m := 2) (by norm_num)
  have hc4' := finite_moment_close hH h0 htr ht0.le hN (m := 4) (by norm_num)
  rw [← hD2] at hc2'
  rw [← hD4] at hc4'
  have hΦ : 0 ≤ Phi (Real.log t) := Phi_nonneg _
  constructor
  · -- `D₂ ≤ (c₂/2) t^{1/3} ≤ (c₂/2) t^{2/3} e^{-C₂Φ}`
    have hbig : 2 * D2 / c2 ≤ t ^ ((1 : ℝ) / 3) := by
      have hpos : 0 ≤ 2 * D2 / c2 := by positivity
      calc 2 * D2 / c2 = ((2 * D2 / c2) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_mul hpos, show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one]
        _ ≤ t ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans htt) (by norm_num)
    have hE := hT t hT'
    have hinv : t ^ (-((1 : ℝ) / 3)) ≤ Real.exp (-C2 * Phi (Real.log t)) := by
      rw [Real.rpow_neg ht0.le, show -C2 * Phi (Real.log t) = -(C2 * Phi (Real.log t)) by ring,
        Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) hE
    have e : t ^ ((1 : ℝ) / 3) = t ^ ((2 : ℝ) / 3) * t ^ (-((1 : ℝ) / 3)) := by
      rw [← Real.rpow_add ht0]; congr 1; norm_num
    have hlow : t ^ ((1 : ℝ) / 3) ≤ t ^ ((2 : ℝ) / 3) * Real.exp (-C2 * Phi (Real.log t)) := by
      rw [e]; exact mul_le_mul_of_nonneg_left hinv (by positivity)
    have hD : D2 ≤ c2 / 2 * (t ^ ((2 : ℝ) / 3) * Real.exp (-C2 * Phi (Real.log t))) := by
      have h1 : D2 = c2 / 2 * (2 * D2 / c2) := by field_simp
      rw [h1]
      exact mul_le_mul_of_nonneg_left (hbig.trans hlow) (by positivity)
    have := (abs_le.mp hc2').1
    linarith
  · have h1 : (1 : ℝ) ≤ t ^ ((4 : ℝ) / 3) := Real.one_le_rpow ht1 (by norm_num)
    have h2' : Real.exp (C4 * Phi (Real.log t)) ≤ Real.exp ((C4 + D4) * Phi (Real.log t)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hΦ)
    have h3 : (1 : ℝ) ≤ Real.exp ((C4 + D4) * Phi (Real.log t)) :=
      Real.one_le_exp (mul_nonneg (by linarith) hΦ)
    have h5 : D4 ≤ D4 * (t ^ ((4 : ℝ) / 3) * Real.exp ((C4 + D4) * Phi (Real.log t))) :=
      le_mul_of_one_le_right hD40 (one_le_mul_of_one_le_of_one_le h1 h3)
    have h6 : C4 * t ^ ((4 : ℝ) / 3) * Real.exp (C4 * Phi (Real.log t)) ≤
        C4 * t ^ ((4 : ℝ) / 3) * Real.exp ((C4 + D4) * Phi (Real.log t)) :=
      mul_le_mul_of_nonneg_left h2' (by positivity)
    have := (abs_le.mp hc4').2
    linarith

/-- **thm:transfer-moments, finite volume** for the permutation chain on
`Λ_N = [1-N, N]` and a nonzero traceless Hermitian `q`: there are `C, c > 0` and `t₀` such that
for all `t ≥ t₀` and all `N ≥ 32 t + 5 log(2+t)`, with `J = J_Λ(t)` and `Φ = Φ(log t)`,

* (i) `c t^{2/3} e^{-CΦ} ≤ E J²` and `E J⁴ ≤ C t^{4/3} e^{CΦ}`;
* (ii) `c t^{p/3} e^{-CΦ} ≤ E|J|^p ≤ C t^{p/3} e^{CΦ}` for every `0 < p ≤ 4`;

and for every `0 < δ < 1/3` there is `t₁` with

* (iii) `P(t^{1/3-δ} < |J| < t^{1/3+δ}) ≥ c e^{-CΦ}` for all `t ≥ t₁` and all such `N`. -/
theorem transfer_moments_finite (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) :
    ∃ C c t₀ : ℝ, 0 < C ∧ 0 < c ∧
      (∀ (t : ℝ), t₀ ≤ t → ∀ N : ℕ, Admissible t N →
        (c * t ^ ((2 : ℝ) / 3) * Real.exp (-C * Phi (Real.log t)) ≤
            ∫ x, x ^ 2 ∂finiteTransferLaw hH N t ∧
          ∫ x, x ^ 4 ∂finiteTransferLaw hH N t ≤
            C * t ^ ((4 : ℝ) / 3) * Real.exp (C * Phi (Real.log t))) ∧
        (∀ p : ℝ, 0 < p → p ≤ 4 →
          c * t ^ (p / 3) * Real.exp (-C * Phi (Real.log t)) ≤
            ∫ x, |x| ^ p ∂finiteTransferLaw hH N t ∧
          ∫ x, |x| ^ p ∂finiteTransferLaw hH N t ≤
            C * t ^ (p / 3) * Real.exp (C * Phi (Real.log t)))) ∧
      (∀ δ : ℝ, 0 < δ → δ < 1 / 3 → ∃ t₁ : ℝ, ∀ (t : ℝ), t₁ ≤ t → ∀ N : ℕ, Admissible t N →
        c * Real.exp (-C * Phi (Real.log t)) ≤
          (finiteTransferLaw hH N t).real (transferWindow δ t)) := by
  obtain ⟨c2, C2, C4, t₀, hc2, hc21, hC2, hC4, ht₀, hcore⟩ := finite_core hH h0 htr
  have hC40 : 0 < C4 := by linarith
  have key : ∀ (t : ℝ), t₀ ≤ t → ∀ N : ℕ, Admissible t N → ∀ p : ℝ, 0 < p → p ≤ 4 →
      c2 ^ 2 / (4 * C4) * t ^ (p / 3) * Real.exp (-(2 * C2 + C4) * Phi (Real.log t)) ≤
        ∫ x, |x| ^ p ∂finiteTransferLaw hH N t ∧
      ∫ x, |x| ^ p ∂finiteTransferLaw hH N t ≤
        (2 * C2 + C4) * t ^ (p / 3) * Real.exp ((2 * C2 + C4) * Phi (Real.log t)) := by
    intro t htt N hN p hp0 hp4
    have := finiteTransferLaw_prob hH N t
    obtain ⟨h2, h4⟩ := hcore t htt N hN
    obtain ⟨-, hup, hlow1, hlow2⟩ :=
      abs_moment_inequalities (finiteTransferLaw hH N t) (integrable_finiteTransferLaw hH t N _)
        hp0 hp4
    have ht1 : 1 ≤ t := (Real.one_le_exp zero_le_one).trans (ht₀.trans htt)
    exact moments_sandwich hc2 hc21 hC2 hC4 ht1 (Phi_nonneg _) hp0 hp4 h2 h4
      (integral_nonneg fun x => by positivity)
      (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg x) p) hup hlow1 hlow2
  refine ⟨2 * C2 + C4, c2 ^ 2 / (4 * C4), t₀, by linarith, by positivity, fun t htt N hN => ?_,
    fun δ hδ0 _ => ?_⟩
  · obtain ⟨hl2, -⟩ := key t htt N hN 2 (by norm_num) (by norm_num)
    obtain ⟨-, hu4⟩ := key t htt N hN 4 (by norm_num) (by norm_num)
    simp only [abs_rpow_two] at hl2
    simp only [abs_rpow_four] at hu4
    exact ⟨⟨hl2, hu4⟩, key t htt N hN⟩
  · obtain ⟨T, hT1, hT⟩ := exp_Phi_le_rpow (a := C4 + C2) (η := δ) (by linarith) hδ0
    refine ⟨max (max t₀ T) ((4 * C4 / c2) ^ (1 / δ)), fun t htt N hN => ?_⟩
    have := finiteTransferLaw_prob hH N t
    have ht₀' : t₀ ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans htt)
    have hT' : T ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans htt)
    have ht1 : 1 ≤ t := hT1.trans hT'
    obtain ⟨h2, h4⟩ := hcore t ht₀' N hN
    have hbig : 4 * C4 / c2 ≤ t ^ δ := by
      have hpos : 0 ≤ 4 * C4 / c2 := by positivity
      calc 4 * C4 / c2 = ((4 * C4 / c2) ^ (1 / δ)) ^ δ := by
            rw [← Real.rpow_mul hpos, show 1 / δ * δ = 1 by field_simp, Real.rpow_one]
        _ ≤ t ^ δ := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans htt) hδ0.le
    exact window_prob (finiteTransferLaw hH N t) (integrable_finiteTransferLaw hH t N _)
      (integrable_finiteTransferLaw hH t N _) hc2 hC4 ht1 (Phi_nonneg _) h2 h4 (hT t hT') hbig

/-- **thm:transfer-moments (ii), growth exponent, finite volume**: along any admissible volumes
`N(t)`, `lim_{t→∞} log E|J_Λ(t)|^p / log t = p/3` for every `0 < p ≤ 4`. -/
theorem transfer_moment_exponent_finite (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) {p : ℝ}
    (hp0 : 0 < p) (hp4 : p ≤ 4) (N : ℝ → ℕ) (hN : ∀ t, Admissible t (N t)) :
    Tendsto (fun t : ℝ => Real.log (∫ x, |x| ^ p ∂finiteTransferLaw hH (N t) t) / Real.log t)
      atTop (𝓝 (p / 3)) := by
  obtain ⟨C, c, t₀, -, hc, hmain, -⟩ := transfer_moments_finite hH h0 htr
  apply log_power_limit (a := c) (b := C) (A := C) (B := C) hc
  filter_upwards [eventually_ge_atTop t₀] with t ht
  exact (hmain t ht (N t) (hN t)).2 p hp0 hp4

/-- **thm:transfer-moments (iii), finite volume**: along any admissible volumes `N(t)`,
`E[J_Λ(t)²; W_t] / E J_Λ(t)² → 1` for every `δ > 0`. -/
theorem transfer_window_carries_variance_finite (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    {δ : ℝ} (hδ0 : 0 < δ) (N : ℝ → ℕ) (hN : ∀ t, Admissible t (N t)) :
    Tendsto (fun t : ℝ =>
      (∫ x in transferWindow δ t, x ^ 2 ∂finiteTransferLaw hH (N t) t) /
        ∫ x, x ^ 2 ∂finiteTransferLaw hH (N t) t) atTop (𝓝 1) := by
  obtain ⟨c2, C2, C4, t₀, hc2, hc21, hC2, hC4, ht₀, hcore⟩ := finite_core hH h0 htr
  obtain ⟨T, hT1, hT⟩ := exp_Phi_le_rpow (a := C4 + C2) (η := δ) (by linarith) hδ0
  have hlow : Tendsto (fun t : ℝ => 1 - 2 * C4 / c2 * t ^ (-δ)) atTop (𝓝 1) := by
    have h1 := (tendsto_rpow_neg_atTop hδ0).const_mul (2 * C4 / c2)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  have hev : ∀ᶠ t : ℝ in atTop, max t₀ T ≤ t := eventually_ge_atTop _
  have hboth : ∀ᶠ t : ℝ in atTop,
      1 - 2 * C4 / c2 * t ^ (-δ) ≤ (∫ x in transferWindow δ t, x ^ 2 ∂finiteTransferLaw hH (N t) t) /
          ∫ x, x ^ 2 ∂finiteTransferLaw hH (N t) t ∧
        (∫ x in transferWindow δ t, x ^ 2 ∂finiteTransferLaw hH (N t) t) /
          ∫ x, x ^ 2 ∂finiteTransferLaw hH (N t) t ≤ 1 := by
    filter_upwards [hev] with t ht
    have := finiteTransferLaw_prob hH (N t) t
    have ht₀' : t₀ ≤ t := (le_max_left _ _).trans ht
    have hT' : T ≤ t := (le_max_right _ _).trans ht
    obtain ⟨h2, h4⟩ := hcore t ht₀' (N t) (hN t)
    obtain ⟨hr1, hr2⟩ := window_ratio (finiteTransferLaw hH (N t) t)
      (integrable_finiteTransferLaw hH t (N t) _) (integrable_finiteTransferLaw hH t (N t) _)
      hc2 hC4 (hT1.trans hT') (Phi_nonneg _) h2 h4 (hT t hT')
    have hm2 : 0 < ∫ x, x ^ 2 ∂finiteTransferLaw hH (N t) t :=
      lt_of_lt_of_le (by have : (0 : ℝ) < t := lt_of_lt_of_le one_pos (hT1.trans hT'); positivity) h2
    exact ⟨by rw [le_div_iff₀ hm2]; exact hr1, by rw [div_le_one hm2]; exact hr2⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    (hboth.mono fun _ h => h.1) (hboth.mono fun _ h => h.2)

/-- **thm:transfer-moments (iii), last claim, finite volume**: along any admissible volumes
`N(t)`, `t^β P(W_t) → ∞` for every `0 < δ < 1/3` and `β > 0`. -/
theorem transfer_window_prob_superpolynomial_finite (hH : qᴴ = q) (h0 : q ≠ 0)
    (htr : trace q = 0) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 3) {β : ℝ} (hβ : 0 < β) (N : ℝ → ℕ)
    (hN : ∀ t, Admissible t (N t)) :
    Tendsto (fun t : ℝ => t ^ β * (finiteTransferLaw hH (N t) t).real (transferWindow δ t))
      atTop atTop := by
  obtain ⟨C, c, t₀, hC, hc, -, hwin⟩ := transfer_moments_finite hH h0 htr
  obtain ⟨t₁, ht₁⟩ := hwin δ hδ0 hδ1
  obtain ⟨T, hT1, hT⟩ := exp_Phi_le_rpow (a := C) (η := β / 2) hC.le (by positivity)
  have hgrow : Tendsto (fun t : ℝ => c * t ^ (β / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < β / 2)).const_mul_atTop hc
  refine tendsto_atTop_mono' _ ?_ hgrow
  filter_upwards [eventually_ge_atTop (max t₁ T)] with t ht
  have ht₁' : t₁ ≤ t := (le_max_left _ _).trans ht
  have hT' : T ≤ t := (le_max_right _ _).trans ht
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le one_pos (hT1.trans hT')
  have hP := ht₁ t ht₁' (N t) (hN t)
  have hE := hT t hT'
  have hinv : t ^ (-(β / 2)) ≤ Real.exp (-C * Phi (Real.log t)) := by
    rw [Real.rpow_neg ht0.le, show -C * Phi (Real.log t) = -(C * Phi (Real.log t)) by ring,
      Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hE
  have e : t ^ (β / 2) = t ^ β * t ^ (-(β / 2)) := by
    rw [← Real.rpow_add ht0]; congr 1; ring
  have htβ : 0 ≤ t ^ β := by positivity
  calc c * t ^ (β / 2) = t ^ β * (c * t ^ (-(β / 2))) := by rw [e]; ring
    _ ≤ t ^ β * (c * Real.exp (-C * Phi (Real.log t))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv hc.le) htβ
    _ ≤ _ := mul_le_mul_of_nonneg_left hP htβ

end Kpz.Experiment
