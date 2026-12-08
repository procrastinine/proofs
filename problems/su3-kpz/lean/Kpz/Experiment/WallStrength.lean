import Kpz.Experiment.WallFinite
import Kpz.Main

/-!
# thm:wall (ii): product domain walls of strength up to `C/√t`

Let `𝒫_μ(t)` be the polarization transferred across the bond `(0, 1)` in the product state `ω_μ`
(`wallTransfer q t μ`), and `χ X_1(t) = ‖∫_0^t τ_u(j_0) du‖²` (`norm_Nt_sq`).

* `wall_interface`: for `μ² t ≤ M` and `t` large, with `θ = |μ| √(t log t)` and
  `r = √(χ X_1(t))`,
  `e^{-c μ² t - c θ} (r - c/√t)₊² - c ≤ 𝒫_μ(t)/μ ≤ e^{c θ} (r + c/√t)² + c`.
  This is the tilted two-measurement estimate in the volume `Λ_N`, `N = ⌈70 t⌉`
  (`wall_finite_upper`, `wall_finite_lower`, with truncation level `Y₀ = 20 Y √(N log t)` and
  `κ = √(log t)/(4 Y √N)`), combined with the finite-volume approximations
  `wallTransfer_rate`, `finiteBondTransfer_rate`.
* `wall_master`: since `χ X_1(t) ≥ √t` for large `t` (thm:bond), this gives
  `e^{-c(μ² t + θ)} (1 - c/√t) - c/√t ≤ 𝒫_μ(t)/(μ χ X_1(t)) ≤ e^{c θ} (1 + c/√t)`.
* `wall_strength`: **thm:wall (ii)**: for every `C` there are `C'`, `t₀` with
  `e^{-C'√(log t)} ≤ 𝒫_μ(t)/(μ χ X_1(t)) ≤ e^{C'√(log t)}` for `t ≥ t₀`, `0 < |μ| ≤ C/√t`.
* `wall_strength_ratio`: if `|μ| √(t log(2 + t)) → 0` then `𝒫_μ(t)/(μ χ X_1(t)) → 1`
  (thm:wall (ii)), in the uniform form: for every `ε > 0` there are `η > 0`, `t₀` such that the ratio
  is within `ε` of `1` whenever `t ≥ t₀` and `0 < |μ| √(t log(2 + t)) ≤ η`.
* `wall_strength_pos`, `wall_strength_scaling`, `wall_strength_exponent`: the consequences
  `𝒫_μ(t)/μ > 0`, `𝒫_μ(t)/μ = t^{2/3} e^{O(Φ(log t))}` and `log(𝒫_μ(t)/μ)/log t → 2/3`, uniformly
  in `0 < |μ| ≤ C/√t` (thm:wall (ii)).

The finite-volume step of the manuscript uses the Lieb--Robinson bound in operator norm
(proof of thm:wall); here it is done in the Hilbert--Schmidt norm (`Kpz.Experiment.VolumeStep`,
`Kpz.Experiment.WallVolume`), with explicit constants.
-/
noncomputable section
open Matrix Finset Real
namespace Kpz.Experiment

open Kpz.CurrentBound Kpz.Rows Kpz.Setting Kpz.Transport
open Kpz.Lax

variable {d : ℕ} [NeZero d]

/-! ### The volume -/

/-- The half-length `N = ⌈70 t⌉` of the volume `Λ_N = [-N+1, N]`. -/
def wallN (t : ℝ) : ℕ := ⌈70 * t⌉₊

lemma wallN_bounds {t : ℝ} (ht : 1 ≤ t) :
    1 ≤ wallN t ∧ 70 * t ≤ (wallN t : ℝ) ∧ (wallN t : ℝ) ≤ 71 * t := by
  have h1 : 70 * t ≤ (wallN t : ℝ) := Nat.le_ceil _
  have h2 : (wallN t : ℝ) < 70 * t + 1 := Nat.ceil_lt_add_one (by linarith)
  refine ⟨?_, h1, by linarith⟩
  have h3 : (1 : ℝ) ≤ (wallN t : ℝ) := by linarith
  exact_mod_cast h3

lemma vol_decay {t n : ℝ} (ht : 1 ≤ t) (hn : 70 * t ≤ n) :
    t * exp (32 * t) * exp (-(n / 2)) ≤ 1 / t := by
  have ht0 : 0 < t := by linarith
  have h1 : exp (32 * t) * exp (-(n / 2)) ≤ exp (-(3 * t)) := by
    rw [← exp_add]; exact exp_le_exp.2 (by linarith)
  have h2 : t ≤ exp t := by linarith [add_one_le_exp t]
  have h3 : t * t ≤ exp (3 * t) := by
    have e : exp (3 * t) = exp t * exp t * exp t := by rw [← exp_add, ← exp_add]; congr 1; ring
    have h4 : 1 ≤ exp t := one_le_exp ht0.le
    have h5 : t * t ≤ exp t * exp t := mul_le_mul h2 h2 ht0.le (exp_pos _).le
    rw [e]
    nlinarith [exp_pos t]
  have h6 : exp (-(3 * t)) * exp (3 * t) = 1 := by rw [← exp_add]; simp
  rw [le_div_iff₀ ht0]
  calc t * exp (32 * t) * exp (-(n / 2)) * t
      = (exp (32 * t) * exp (-(n / 2))) * (t * t) := by ring
    _ ≤ exp (-(3 * t)) * exp (3 * t) := mul_le_mul h1 h3 (by positivity) (exp_pos _).le
    _ = 1 := h6

/-- `‖A_N‖` is within `2‖j_0‖/√t` of `‖A‖`. -/
lemma wall_volume_norm (q : Matrix (Fin d) (Fin d) ℂ) {t : ℝ} (ht : 1 ≤ t) :
    |‖finiteBondTransfer q (1 - (wallN t : ℤ)) (2 * wallN t) t‖ - ‖Nt q t‖| ≤
      2 * ‖jv q 0‖ / Real.sqrt t := by
  obtain ⟨hN, hn1, -⟩ := wallN_bounds ht
  have ht0 : 0 < t := by linarith
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  have h1 := finiteBondTransfer_rate q hN ht0.le
  have h2 := abs_norm_sub_norm_le (finiteBondTransfer q (1 - (wallN t : ℤ)) (2 * wallN t) t)
    (Nt q t)
  have h3 : exp (-1) ^ wallN t ≤ exp (-((wallN t : ℝ) / 2)) := by
    rw [← exp_nat_mul]
    exact exp_le_exp.2 (by linarith)
  have h4 := vol_decay ht hn1
  have h5 : 1 / t ≤ 1 / Real.sqrt t := by
    have h6 : Real.sqrt t ≤ t := by
      rw [Real.sqrt_le_iff]; exact ⟨ht0.le, by nlinarith⟩
    exact one_div_le_one_div_of_le hst h6
  have hj : 0 ≤ ‖jv q 0‖ := norm_nonneg _
  have h7 : t * ‖jv q 0‖ * exp (32 * t) * exp (-1) ^ wallN t ≤ ‖jv q 0‖ * (1 / Real.sqrt t) := by
    calc t * ‖jv q 0‖ * exp (32 * t) * exp (-1) ^ wallN t
        = ‖jv q 0‖ * (t * exp (32 * t) * exp (-1) ^ wallN t) := by ring
      _ ≤ ‖jv q 0‖ * (t * exp (32 * t) * exp (-((wallN t : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) hj
      _ ≤ ‖jv q 0‖ * (1 / Real.sqrt t) := mul_le_mul_of_nonneg_left (h4.trans h5) hj
  calc |‖finiteBondTransfer q (1 - (wallN t : ℤ)) (2 * wallN t) t‖ - ‖Nt q t‖|
      ≤ 2 * (t * ‖jv q 0‖ * exp (32 * t) * exp (-1) ^ wallN t) := h2.trans h1
    _ ≤ 2 * (‖jv q 0‖ * (1 / Real.sqrt t)) := by linarith
    _ = 2 * ‖jv q 0‖ / Real.sqrt t := by ring

/-- `ω_μ(A_N)/μ` is within `9 √χ ‖j_0‖` of `𝒫_μ(t)/μ`. -/
lemma wall_volume_transfer {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ = q) (h0 : q ≠ 0)
    (hq : trace q = 0) {t : ℝ} (ht : 1 ≤ t) {μ : ℝ} (hμ : μ ≠ 0) (hμχ : μ ^ 2 * chi q ≤ 1 / 4) :
    |wallTraceTransfer q (wallN t) t μ / μ - wallTransfer q t μ / μ| ≤
      9 * Real.sqrt (chi q) * ‖jv q 0‖ := by
  obtain ⟨hN, hn1, -⟩ := wallN_bounds ht
  have ht0 : 0 < t := by linarith
  have hμa : 0 < |μ| := abs_pos.2 hμ
  have h1 := wallTransfer_rate hH h0 hq ht0.le hμχ hN
  rw [← wallTraceTransfer_eq hH (wallN t) hN t μ] at h1
  have h3 : exp (-(1 / 2)) ^ wallN t = exp (-((wallN t : ℝ) / 2)) := by
    rw [← exp_nat_mul]; congr 1; ring
  have h4 := vol_decay ht hn1
  have h5 : 1 / t ≤ 1 := by rw [div_le_one ht0]; exact ht
  have hj : 0 ≤ ‖jv q 0‖ := norm_nonneg _
  rw [← sub_div, abs_div, div_le_iff₀ hμa]
  refine h1.trans ?_
  rw [h3]
  have h6 : t * exp (32 * t) * exp (-((wallN t : ℝ) / 2)) ≤ 1 := h4.trans h5
  calc 9 * (|μ| * Real.sqrt (chi q) * (t * ‖jv q 0‖ * exp (32 * t))) *
        exp (-((wallN t : ℝ) / 2))
      = 9 * Real.sqrt (chi q) * ‖jv q 0‖ * |μ| *
          (t * exp (32 * t) * exp (-((wallN t : ℝ) / 2))) := by ring
    _ ≤ 9 * Real.sqrt (chi q) * ‖jv q 0‖ * |μ| * 1 :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = 9 * Real.sqrt (chi q) * ‖jv q 0‖ * |μ| := mul_one _

/-! ### The parameters -/

lemma sq_exp_neg_log {t : ℝ} (ht : 1 ≤ t) : t ^ 2 * exp (-(3 * Real.log t)) ≤ 1 := by
  have ht0 : 0 < t := by linarith
  have e : exp (-(3 * Real.log t)) = (1 / t) ^ 3 := by
    rw [show -(3 * Real.log t) = ((3 : ℕ) : ℝ) * (-Real.log t) by push_cast; ring, exp_nat_mul,
      exp_neg, exp_log ht0, one_div]
  rw [e]
  have h1 : t ^ 2 * (1 / t) ^ 3 = 1 / t := by field_simp
  rw [h1, div_le_one ht0]
  exact ht

lemma sqrt_two_mul_le {t n : ℝ} (ht : 0 ≤ t) (hn : n ≤ 71 * t) :
    Real.sqrt (2 * n) ≤ 12 * Real.sqrt t := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt ht]
  linarith

/-- The choice of the truncation level `Y₀` and of `κ`. -/
lemma wall_params {t Y n : ℝ} (ht : 1 ≤ t) (hl : 1 ≤ Real.log t) (hY : 0 < Y)
    (hn1 : 70 * t ≤ n) (hn2 : n ≤ 71 * t) (μ : ℝ) :
    0 ≤ Real.sqrt (Real.log t) / (4 * Y * Real.sqrt n) ∧
    0 ≤ 20 * Y * Real.sqrt n * Real.sqrt (Real.log t) ∧
    Real.sqrt (Real.log t) / (4 * Y * Real.sqrt n) *
      (20 * Y * Real.sqrt n * Real.sqrt (Real.log t)) = 5 * Real.log t ∧
    (Real.sqrt (Real.log t) / (4 * Y * Real.sqrt n)) ^ 2 * Y ^ 2 * n = Real.log t / 16 ∧
    2 * |μ| * (20 * Y * Real.sqrt n * Real.sqrt (Real.log t)) ≤
      360 * Y * (|μ| * Real.sqrt (t * Real.log t)) := by
  have ht0 : 0 < t := by linarith
  have hn0 : 0 < n := by linarith
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hl0 : 0 ≤ Real.log t := by linarith
  have hsl : Real.sqrt (Real.log t) ^ 2 = Real.log t := Real.sq_sqrt hl0
  have hsn2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn0.le
  refine ⟨by positivity, by positivity, ?_, ?_, ?_⟩
  · field_simp
    rw [hsl]; ring
  · rw [div_pow, mul_pow, mul_pow, hsl, hsn2]
    field_simp
    ring
  · have h1 : Real.sqrt n ≤ 9 * Real.sqrt t := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt ht0.le]
      linarith
    rw [Real.sqrt_mul ht0.le]
    have h2 : 0 ≤ |μ| * Y * Real.sqrt (Real.log t) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 h2]

lemma wall_delta_le {t Y n μ M : ℝ} (ht : 1 ≤ t) (hY : 0 < Y) (hn2 : n ≤ 71 * t)
    (hm : μ ^ 2 * t ≤ M) :
    8 * μ ^ 2 * Y ^ 3 * Real.sqrt (2 * n) ≤ 96 * Y ^ 3 * M / Real.sqrt t := by
  have ht0 : 0 < t := by linarith
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  have h1 := sqrt_two_mul_le ht0.le hn2
  have h2 : μ ^ 2 * Real.sqrt t ≤ M / Real.sqrt t := by
    rw [le_div_iff₀ hst, mul_assoc, Real.mul_self_sqrt ht0.le]
    exact hm
  calc 8 * μ ^ 2 * Y ^ 3 * Real.sqrt (2 * n)
      ≤ 8 * μ ^ 2 * Y ^ 3 * (12 * Real.sqrt t) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 96 * Y ^ 3 * (μ ^ 2 * Real.sqrt t) := by ring
    _ ≤ 96 * Y ^ 3 * (M / Real.sqrt t) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 96 * Y ^ 3 * M / Real.sqrt t := by ring

lemma wall_tail_upper {t Y n μ M κ : ℝ} (ht : 1 ≤ t) (hY : 0 < Y) (hn0 : 0 ≤ n)
    (hn2 : n ≤ 71 * t) (hm : μ ^ 2 * t ≤ M)
    (hκ2 : κ ^ 2 * Y ^ 2 * n = Real.log t / 16) :
    (2 * (2 * n) * Y) ^ 2 * (exp (-(5 * Real.log t)) *
      (2 * exp (4 * (2 * |μ| + κ) ^ 2 * (2 * Y ^ 2 * (2 * n))))) ≤
      161312 * Y ^ 2 * exp (9088 * Y ^ 2 * M) := by
  have ht0 : 0 < t := by linarith
  have h1 : (2 * |μ| + κ) ^ 2 ≤ 8 * μ ^ 2 + 2 * κ ^ 2 := by
    nlinarith [sq_nonneg (2 * |μ| - κ), sq_abs μ]
  have h2 : μ ^ 2 * n ≤ 71 * M := by
    nlinarith [mul_le_mul_of_nonneg_left hn2 (sq_nonneg μ)]
  have hexp : 4 * (2 * |μ| + κ) ^ 2 * (2 * Y ^ 2 * (2 * n)) ≤
      9088 * Y ^ 2 * M + 2 * Real.log t := by
    calc 4 * (2 * |μ| + κ) ^ 2 * (2 * Y ^ 2 * (2 * n))
        = 16 * (Y ^ 2 * n) * (2 * |μ| + κ) ^ 2 := by ring
      _ ≤ 16 * (Y ^ 2 * n) * (8 * μ ^ 2 + 2 * κ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 128 * Y ^ 2 * (μ ^ 2 * n) + 32 * (κ ^ 2 * Y ^ 2 * n) := by ring
      _ ≤ 128 * Y ^ 2 * (71 * M) + 32 * (Real.log t / 16) := by
          rw [hκ2]
          have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 128 * Y ^ 2)
          linarith
      _ = 9088 * Y ^ 2 * M + 2 * Real.log t := by ring
  have h3 : exp (-(5 * Real.log t)) * exp (9088 * Y ^ 2 * M + 2 * Real.log t) =
      exp (9088 * Y ^ 2 * M) * exp (-(3 * Real.log t)) := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  have h4 : (2 * (2 * n) * Y) ^ 2 ≤ 80656 * Y ^ 2 * t ^ 2 := by
    have h5 : 2 * (2 * n) * Y ≤ 284 * t * Y := by nlinarith
    have h6 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * (2 * n) * Y) h5 2
    nlinarith
  have h7 := sq_exp_neg_log ht
  calc (2 * (2 * n) * Y) ^ 2 * (exp (-(5 * Real.log t)) *
        (2 * exp (4 * (2 * |μ| + κ) ^ 2 * (2 * Y ^ 2 * (2 * n)))))
      ≤ (80656 * Y ^ 2 * t ^ 2) * (exp (-(5 * Real.log t)) *
        (2 * exp (9088 * Y ^ 2 * M + 2 * Real.log t))) := by
        refine mul_le_mul h4 ?_ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (exp_le_exp.2 hexp) (by norm_num)) (exp_pos _).le
    _ = 161312 * Y ^ 2 * exp (9088 * Y ^ 2 * M) * (t ^ 2 * exp (-(3 * Real.log t))) := by
        linear_combination (161312 * Y ^ 2 * t ^ 2) * h3
    _ ≤ 161312 * Y ^ 2 * exp (9088 * Y ^ 2 * M) * 1 :=
        mul_le_mul_of_nonneg_left h7 (by positivity)
    _ = _ := mul_one _

lemma wall_tail_lower {t Y n κ : ℝ} (ht : 1 ≤ t) (hl : 0 ≤ Real.log t) (hY : 0 < Y)
    (hn0 : 0 ≤ n) (hn2 : n ≤ 71 * t) (hκ2 : κ ^ 2 * Y ^ 2 * n = Real.log t / 16) :
    (2 * (2 * n) * Y) ^ 2 * (exp (-(5 * Real.log t)) *
      (2 * exp (4 * κ ^ 2 * (2 * Y ^ 2 * (2 * n))))) ≤ 161312 * Y ^ 2 := by
  have ht0 : 0 < t := by linarith
  have hexp : 4 * κ ^ 2 * (2 * Y ^ 2 * (2 * n)) = Real.log t := by
    rw [show 4 * κ ^ 2 * (2 * Y ^ 2 * (2 * n)) = 16 * (κ ^ 2 * Y ^ 2 * n) by ring, hκ2]; ring
  have h3 : exp (-(5 * Real.log t)) * exp (Real.log t) ≤ exp (-(3 * Real.log t)) := by
    rw [← exp_add]; exact exp_le_exp.2 (by linarith)
  have h4 : (2 * (2 * n) * Y) ^ 2 ≤ 80656 * Y ^ 2 * t ^ 2 := by
    have h5 : 2 * (2 * n) * Y ≤ 284 * t * Y := by nlinarith
    have h6 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * (2 * n) * Y) h5 2
    nlinarith
  have h7 := sq_exp_neg_log ht
  rw [hexp]
  calc (2 * (2 * n) * Y) ^ 2 * (exp (-(5 * Real.log t)) * (2 * exp (Real.log t)))
      = 2 * ((2 * (2 * n) * Y) ^ 2 * (exp (-(5 * Real.log t)) * exp (Real.log t))) := by ring
    _ ≤ 2 * ((80656 * Y ^ 2 * t ^ 2) * exp (-(3 * Real.log t))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul h4 h3 (by positivity) (by positivity))
          (by norm_num)
    _ = 161312 * Y ^ 2 * (t ^ 2 * exp (-(3 * Real.log t))) := by ring
    _ ≤ 161312 * Y ^ 2 * 1 := mul_le_mul_of_nonneg_left h7 (by positivity)
    _ = _ := mul_one _

lemma wall_lam_le {t Y n μ M : ℝ} (ht : 1 ≤ t) (hY : 0 < Y) (hn2 : n ≤ 71 * t)
    (hμ : μ ≠ 0) (hm : μ ^ 2 * t ≤ M) :
    exp (4 * μ ^ 2 * Y ^ 2 * (2 * n)) * (8 * μ ^ 2 * Y ^ 3 * Real.sqrt (2 * n)) / |μ| ≤
      96 * Y ^ 3 * (1 + M) * exp (568 * Y ^ 2 * M) := by
  have ht0 : 0 < t := by linarith
  have hμa : 0 < |μ| := abs_pos.2 hμ
  have h2 : μ ^ 2 * n ≤ 71 * M := by
    nlinarith [mul_le_mul_of_nonneg_left hn2 (sq_nonneg μ)]
  have h1 : exp (4 * μ ^ 2 * Y ^ 2 * (2 * n)) ≤ exp (568 * Y ^ 2 * M) := by
    apply exp_le_exp.2
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 8 * Y ^ 2)
    linarith
  have h3 := sqrt_two_mul_le ht0.le hn2
  have h4 : |μ| * Real.sqrt t ≤ 1 + M := by
    have e : (|μ| * Real.sqrt t) ^ 2 = μ ^ 2 * t := by
      rw [mul_pow, sq_abs, Real.sq_sqrt ht0.le]
    nlinarith [sq_nonneg (|μ| * Real.sqrt t - 1)]
  have e : exp (4 * μ ^ 2 * Y ^ 2 * (2 * n)) * (8 * μ ^ 2 * Y ^ 3 * Real.sqrt (2 * n)) / |μ| =
      exp (4 * μ ^ 2 * Y ^ 2 * (2 * n)) * (8 * Y ^ 3 * (|μ| * Real.sqrt (2 * n))) := by
    rw [← sq_abs μ]
    field_simp
  rw [e]
  have h5 : |μ| * Real.sqrt (2 * n) ≤ 12 * (1 + M) := by
    calc |μ| * Real.sqrt (2 * n) ≤ |μ| * (12 * Real.sqrt t) :=
          mul_le_mul_of_nonneg_left h3 hμa.le
      _ = 12 * (|μ| * Real.sqrt t) := by ring
      _ ≤ 12 * (1 + M) := by linarith
  calc exp (4 * μ ^ 2 * Y ^ 2 * (2 * n)) * (8 * Y ^ 3 * (|μ| * Real.sqrt (2 * n)))
      ≤ exp (568 * Y ^ 2 * M) * (8 * Y ^ 3 * (12 * (1 + M))) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_left h5 (by positivity)) (by positivity)
          (exp_pos _).le
    _ = _ := by ring

/-! ### The estimate on the infinite chain -/

/-- **The tilted estimate on the infinite chain.**  For `μ² t ≤ M` and `t` large, with
`θ = |μ| √(t log t)` and `r = ‖∫_0^t τ_u(j_0) du‖`,
`e^{-c μ² t - c θ} (r - c/√t)₊² - c ≤ 𝒫_μ(t)/μ ≤ e^{c θ} (r + c/√t)² + c`. -/
theorem wall_interface {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ = q) (h0 : q ≠ 0)
    (hq : trace q = 0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ c t₀ : ℝ, 0 ≤ c ∧ 1 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t → 1 ≤ Real.log t → ∀ μ : ℝ, μ ≠ 0 →
      μ ^ 2 * t ≤ M →
      wallTransfer q t μ / μ ≤ exp (c * (|μ| * Real.sqrt (t * Real.log t))) *
          (‖Nt q t‖ + c / Real.sqrt t) ^ 2 + c ∧
      exp (-(c * (μ ^ 2 * t)) - c * (|μ| * Real.sqrt (t * Real.log t))) *
          (max (‖Nt q t‖ - c / Real.sqrt t) 0) ^ 2 - c ≤ wallTransfer q t μ / μ := by
  obtain ⟨G, hG, y, hy0, hy⟩ := exists_unitary_real_diag hH hq
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = 1 + ∑ c, |y c| := ⟨_, rfl⟩
  have hY0 : 0 < Y := by
    have : 0 ≤ ∑ c, |y c| := Finset.sum_nonneg fun c _ => abs_nonneg _
    linarith
  have hY : ∀ c, |y c| ≤ Y := fun c => by
    have := Finset.single_le_sum (fun i _ => abs_nonneg (y i)) (Finset.mem_univ c)
    linarith
  have hχ : 0 < chi q := chi_pos hH h0
  have hj0 : 0 ≤ ‖jv q 0‖ := norm_nonneg _
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = 360 * Y := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ, c₂ = 2 * ‖jv q 0‖ + 96 * Y ^ 3 * M := ⟨_, rfl⟩
  obtain ⟨c₃, hc₃⟩ : ∃ c₃ : ℝ, c₃ = 161312 * Y ^ 2 * exp (9088 * Y ^ 2 * M) +
      96 * Y ^ 3 * (1 + M) * exp (568 * Y ^ 2 * M) + 9 * Real.sqrt (chi q) * ‖jv q 0‖ := ⟨_, rfl⟩
  obtain ⟨c₄, hc₄⟩ : ∃ c₄ : ℝ, c₄ = 284 * Y ^ 2 := ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := by rw [hc₁]; positivity
  have hc₂0 : 0 ≤ c₂ := by rw [hc₂]; positivity
  have hc₃0 : 0 ≤ c₃ := by rw [hc₃]; positivity
  have hc₄0 : 0 ≤ c₄ := by rw [hc₄]; positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = c₁ + c₂ + c₃ + c₄ := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hcc₁ : c₁ ≤ c := by linarith
  have hcc₂ : c₂ ≤ c := by linarith
  have hcc₃ : c₃ ≤ c := by linarith
  have hcc₄ : c₄ ≤ c := by linarith
  refine ⟨c, max 1 (4 * M * (Y ^ 2 + chi q)), hc0, le_max_left _ _, ?_⟩
  intro t ht hl μ hμ hm
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 < t := by linarith
  have ht4 : 4 * M * (Y ^ 2 + chi q) ≤ t := (le_max_right _ _).trans ht
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  have hμa : 0 < |μ| := abs_pos.2 hμ
  have hμsq : 0 < μ ^ 2 := sq_pos_iff.mpr hμ
  have hm0 : 0 < μ ^ 2 * t := mul_pos hμsq ht0
  have hMpos : 0 < M := lt_of_lt_of_le hm0 hm
  -- smallness of `μ`
  have hsmall : 4 * μ ^ 2 * (Y ^ 2 + chi q) ≤ 1 := by
    have h1 : μ ^ 2 * (4 * M * (Y ^ 2 + chi q)) ≤ M :=
      (mul_le_mul_of_nonneg_left ht4 (sq_nonneg μ)).trans hm
    have h2 : (4 * μ ^ 2 * (Y ^ 2 + chi q)) * M ≤ 1 * M := by linarith
    exact le_of_mul_le_mul_right h2 hMpos
  have hμχ : μ ^ 2 * chi q ≤ 1 / 4 := by
    nlinarith [mul_nonneg (sq_nonneg μ) (sq_nonneg Y)]
  have hμY : |μ| * Y ≤ 1 / 2 := by
    have h1 : (|μ| * Y) ^ 2 ≤ 1 / 4 := by
      rw [mul_pow, sq_abs]
      nlinarith [mul_nonneg (sq_nonneg μ) hχ.le]
    by_contra hcon
    push_neg at hcon
    nlinarith
  -- the volume and the parameters
  obtain ⟨hN, hn1, hn2⟩ := wallN_bounds ht1
  have hvolA := abs_le.1 (wall_volume_norm q ht1)
  have hvolT := abs_le.1 (wall_volume_transfer hH h0 hq ht1 hμ hμχ)
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = wallN t := ⟨_, rfl⟩
  rw [← hNdef] at hN hn1 hn2 hvolA hvolT
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (N : ℝ) := ⟨_, rfl⟩
  rw [← hn] at hn1 hn2
  have hn0 : 0 ≤ n := by linarith
  have hcast : ((2 * N : ℕ) : ℝ) = 2 * n := by rw [hn]; push_cast; ring
  obtain ⟨hκ0, hY₀0, hκY, hκ2, hb1⟩ := wall_params ht1 hl hY0 hn1 hn2 μ
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = Real.sqrt (Real.log t) / (4 * Y * Real.sqrt n) := ⟨_, rfl⟩
  obtain ⟨Y₀, hY₀def⟩ : ∃ Y₀ : ℝ, Y₀ = 20 * Y * Real.sqrt n * Real.sqrt (Real.log t) :=
    ⟨_, rfl⟩
  rw [← hκdef, ← hY₀def] at hκY
  rw [← hκdef] at hκ0 hκ2
  rw [← hY₀def] at hY₀0 hb1
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = |μ| * Real.sqrt (t * Real.log t) := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  rw [← hθ, ← hc₁] at hb1
  rw [← hθ]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ‖Nt q t‖ := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; exact norm_nonneg _
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ‖finiteBondTransfer q (1 - (N : ℤ)) (2 * N) t‖ := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; exact norm_nonneg _
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = wallTraceTransfer q N t μ / μ := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = wallTransfer q t μ / μ := ⟨_, rfl⟩
  rw [← ha, ← hr] at hvolA
  rw [← hT, ← hP] at hvolT
  rw [← hr, ← hP]
  have hup := wall_finite_upper hH hG hy hy0 hY0 hY hμ hμY (by omega : 0 < N) t (Y₀ := Y₀) hκ0
  have hlo := wall_finite_lower hH hG hy hy0 hY0 hY hμ hμY (by omega : 0 < N) t (Y₀ := Y₀) hκ0
  rw [hcast, ← hT, ← ha, hκY] at hup hlo
  have hδ := wall_delta_le ht1 hY0 hn2 hm
  have htU := wall_tail_upper ht1 hY0 hn0 hn2 hm hκ2
  have htL := wall_tail_lower ht1 (by linarith) hY0 hn0 hn2 hκ2
  have hlam := wall_lam_le ht1 hY0 hn2 hμ hm
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = 8 * μ ^ 2 * Y ^ 3 * Real.sqrt (2 * n) := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by rw [hδdef]; positivity
  rw [← hδdef] at hδ hup hlo hlam
  obtain ⟨tU, htUdef⟩ : ∃ tU : ℝ, tU = (2 * (2 * n) * Y) ^ 2 * (exp (-(5 * Real.log t)) *
      (2 * exp (4 * (2 * |μ| + κ) ^ 2 * (2 * Y ^ 2 * (2 * n))))) := ⟨_, rfl⟩
  obtain ⟨tL, htLdef⟩ : ∃ tL : ℝ, tL = (2 * (2 * n) * Y) ^ 2 * (exp (-(5 * Real.log t)) *
      (2 * exp (4 * κ ^ 2 * (2 * Y ^ 2 * (2 * n))))) := ⟨_, rfl⟩
  obtain ⟨lamT, hlamdef⟩ : ∃ lamT : ℝ, lamT = exp (4 * μ ^ 2 * Y ^ 2 * (2 * n)) * δ / |μ| :=
    ⟨_, rfl⟩
  have htL0 : 0 ≤ tL := by rw [htLdef]; positivity
  rw [← htUdef] at hup htU
  rw [← htLdef] at hlo htL
  rw [← hlamdef] at hup hlo hlam
  have hexp1 : (1 : ℝ) ≤ exp (9088 * Y ^ 2 * M) := one_le_exp (by positivity)
  have hdiv : c₂ / Real.sqrt t ≤ c / Real.sqrt t := by gcongr
  have hc₂e : c₂ / Real.sqrt t = 2 * ‖jv q 0‖ / Real.sqrt t + 96 * Y ^ 3 * M / Real.sqrt t := by
    rw [hc₂, add_div]
  constructor
  · -- upper bound
    have h1 : exp (2 * |μ| * Y₀) ≤ exp (c * θ) :=
      exp_le_exp.2 (hb1.trans (mul_le_mul_of_nonneg_right hcc₁ hθ0))
    have h2 : a + δ ≤ r + c / Real.sqrt t := by linarith [hvolA.2]
    have h3 : (a + δ) ^ 2 ≤ (r + c / Real.sqrt t) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    have h4 : tU + lamT + 9 * Real.sqrt (chi q) * ‖jv q 0‖ ≤ c := by
      rw [hc₃] at hcc₃; linarith
    have h5 : exp (2 * |μ| * Y₀) * (a + δ) ^ 2 ≤
        exp (c * θ) * (r + c / Real.sqrt t) ^ 2 :=
      mul_le_mul h1 h3 (sq_nonneg _) (exp_pos _).le
    linarith [hvolT.1]
  · -- lower bound
    have hF1 : exp (-(2 * (2 * n) * μ ^ 2 * Y ^ 2) - 2 * |μ| * Y₀) ≤ 1 := by
      rw [← exp_zero]
      apply exp_le_exp.2
      have h6 : 0 ≤ 2 * (2 * n) * μ ^ 2 * Y ^ 2 := by positivity
      have h7 : 0 ≤ 2 * |μ| * Y₀ := by positivity
      linarith
    have hF2 : exp (-(c * (μ ^ 2 * t)) - c * θ) ≤
        exp (-(2 * (2 * n) * μ ^ 2 * Y ^ 2) - 2 * |μ| * Y₀) := by
      apply exp_le_exp.2
      have h6 : 2 * (2 * n) * μ ^ 2 * Y ^ 2 ≤ c₄ * (μ ^ 2 * t) := by
        rw [hc₄]
        have := mul_le_mul_of_nonneg_left hn2 (by positivity : (0 : ℝ) ≤ 4 * μ ^ 2 * Y ^ 2)
        linarith
      have h7 : c₄ * (μ ^ 2 * t) ≤ c * (μ ^ 2 * t) := mul_le_mul_of_nonneg_right hcc₄ hm0.le
      have h8 : c₁ * θ ≤ c * θ := mul_le_mul_of_nonneg_right hcc₁ hθ0
      linarith
    have hX : (max (r - c / Real.sqrt t) 0) ^ 2 ≤ (max (a - δ) 0) ^ 2 := by
      refine pow_le_pow_left₀ (le_max_right _ _) (max_le_max ?_ le_rfl) 2
      linarith [hvolA.1]
    have h5 : exp (-(c * (μ ^ 2 * t)) - c * θ) * (max (r - c / Real.sqrt t) 0) ^ 2 ≤
        exp (-(2 * (2 * n) * μ ^ 2 * Y ^ 2) - 2 * |μ| * Y₀) * (max (a - δ) 0) ^ 2 :=
      mul_le_mul hF2 hX (sq_nonneg _) (exp_pos _).le
    have h6 : exp (-(2 * (2 * n) * μ ^ 2 * Y ^ 2) - 2 * |μ| * Y₀) * tL ≤ tL := by
      have := mul_le_mul_of_nonneg_right hF1 htL0
      linarith
    have h4 : tL + lamT + 9 * Real.sqrt (chi q) * ‖jv q 0‖ ≤ c := by
      rw [hc₃] at hcc₃
      have : 161312 * Y ^ 2 ≤ 161312 * Y ^ 2 * exp (9088 * Y ^ 2 * M) := by
        have := mul_le_mul_of_nonneg_left hexp1 (by positivity : (0 : ℝ) ≤ 161312 * Y ^ 2)
        linarith
      linarith
    have h9 : exp (-(2 * (2 * n) * μ ^ 2 * Y ^ 2) - 2 * |μ| * Y₀) *
        ((max (a - δ) 0) ^ 2 - tL) =
        exp (-(2 * (2 * n) * μ ^ 2 * Y ^ 2) - 2 * |μ| * Y₀) * (max (a - δ) 0) ^ 2 -
          exp (-(2 * (2 * n) * μ ^ 2 * Y ^ 2) - 2 * |μ| * Y₀) * tL := by ring
    rw [h9] at hlo
    linarith [hvolT.2]

/-! ### Comparison with `χ X_1(t)` -/

/-- `χ X_1(t) ≥ √t` for large `t` (from thm:bond). -/
lemma bond_ge_sqrt (hd : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ = q) (h0 : q ≠ 0)
    (hq : trace q = 0) : ∃ t₁ : ℝ, 1 ≤ t₁ ∧ ∀ t : ℝ, t₁ ≤ t → Real.sqrt t ≤ ‖Nt q t‖ ^ 2 := by
  obtain ⟨c₀, C, t₀, hc₀, hb⟩ := Kpz.Main.bond hd
  have hχ := chi_pos hH h0
  obtain ⟨T, hT1, hT⟩ := exp_Phi_le_rpow (a := |C|) (η := 1 / 12) (abs_nonneg C) (by norm_num)
  refine ⟨max (max t₀ T) (((chi q * c₀)⁻¹) ^ (1 / (1 / 12 : ℝ))),
    hT1.trans ((le_max_right _ _).trans (le_max_left _ _)), fun t ht => ?_⟩
  have ht₀ : t₀ ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have hT' : T ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have ht1 : 1 ≤ t := hT1.trans hT'
  have ht0 : 0 < t := by linarith
  obtain ⟨hl, -⟩ := hb q hH h0 hq t ht₀
  rw [norm_Nt_sq hH h0 hq t]
  have hu := hT t hT'
  have hbig : (chi q * c₀)⁻¹ ≤ t ^ (1 / 12 : ℝ) := by
    have hpos : 0 ≤ (chi q * c₀)⁻¹ := by positivity
    calc (chi q * c₀)⁻¹ = (((chi q * c₀)⁻¹) ^ (1 / (1 / 12 : ℝ))) ^ (1 / 12 : ℝ) := by
          rw [← Real.rpow_mul hpos]; norm_num
      _ ≤ t ^ (1 / 12 : ℝ) :=
          Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans ht) (by norm_num)
  have e23 : t ^ ((2 : ℝ) / 3) = Real.sqrt t * t ^ (1 / 12 : ℝ) * t ^ (1 / 12 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht0, ← Real.rpow_add ht0]; norm_num
  obtain ⟨u, hudef⟩ : ∃ u : ℝ, u = t ^ (1 / 12 : ℝ) := ⟨_, rfl⟩
  rw [← hudef] at hu hbig e23
  have hu0 : 0 < u := by rw [hudef]; exact Real.rpow_pos_of_pos ht0 _
  have hΦ := Phi_nonneg (Real.log t)
  have hE : exp (-(|C| * Phi (Real.log t))) ≤ exp (-C * Phi (Real.log t)) := by
    apply exp_le_exp.2
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) hΦ]
  have hE2 : exp (-(|C| * Phi (Real.log t))) * exp (|C| * Phi (Real.log t)) = 1 := by
    rw [← exp_add]; simp
  have hue : 1 ≤ u * exp (-C * Phi (Real.log t)) := by
    have h1 : 1 ≤ u * exp (-(|C| * Phi (Real.log t))) := by
      rw [← hE2, mul_comm u]; exact mul_le_mul_of_nonneg_left hu (exp_pos _).le
    exact h1.trans (mul_le_mul_of_nonneg_left hE hu0.le)
  have hcu : 1 ≤ chi q * c₀ * u := by
    have hpos : 0 < chi q * c₀ := by positivity
    have := mul_le_mul_of_nonneg_left hbig hpos.le
    rwa [mul_inv_cancel₀ hpos.ne'] at this
  rw [e23] at hl
  have hs : 0 ≤ Real.sqrt t := Real.sqrt_nonneg _
  calc Real.sqrt t = Real.sqrt t * 1 * 1 := by ring
    _ ≤ Real.sqrt t * (chi q * c₀ * u) * (u * exp (-C * Phi (Real.log t))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hcu hs) hue zero_le_one (by positivity)
    _ = chi q * (c₀ * (Real.sqrt t * u * u) * exp (-C * Phi (Real.log t))) := by ring
    _ ≤ chi q * ∑' x : ℤ, |(x : ℝ)| * ct q t x := mul_le_mul_of_nonneg_left hl hχ.le

lemma sq_max_sub_ge {r x : ℝ} (hr1 : 1 ≤ r) (hx0 : 0 ≤ x) :
    r ^ 2 * (1 - 2 * x) ≤ (max (r - x) 0) ^ 2 := by
  rcases le_total x r with h | h
  · rw [max_eq_left (by linarith)]
    nlinarith [mul_nonneg hx0 (mul_nonneg (by linarith : (0 : ℝ) ≤ r)
      (by linarith : (0 : ℝ) ≤ r - 1)), sq_nonneg x]
  · rw [max_eq_right (by linarith)]
    have h1 : 0 ≤ 2 * x - 1 := by linarith
    have h2 : 0 ≤ r ^ 2 * (2 * x - 1) := mul_nonneg (sq_nonneg r) h1
    have h3 : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [h3]
    linarith

lemma sq_add_le_mul {r x c : ℝ} (hr1 : 1 ≤ r) (hx0 : 0 ≤ x) (hxc : x ≤ c) :
    (r + x) ^ 2 ≤ r ^ 2 * (1 + 2 * x + c * x) := by
  have h5 : x * x ≤ c * x := mul_le_mul_of_nonneg_right hxc hx0
  have h6 : (0 : ℝ) ≤ r ^ 2 - 1 := by nlinarith
  have h7 := mul_nonneg hx0 (mul_nonneg (by linarith : (0 : ℝ) ≤ r)
    (by linarith : (0 : ℝ) ≤ r - 1))
  have h8 := mul_nonneg (mul_nonneg hx0 hx0) h6
  have h9 := mul_le_mul_of_nonneg_left h5 (sq_nonneg r)
  nlinarith

/-- **The ratio `𝒫_μ(t)/(μ χ X_1(t))`.**  For `μ² t ≤ M` and `t` large, with
`θ = |μ| √(t log t)`,
`e^{-c(μ² t + θ)} (1 - c/√t) - c/√t ≤ 𝒫_μ(t)/(μ χ X_1(t)) ≤ e^{c θ} (1 + c/√t)`. -/
theorem wall_master (hd : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ = q) (h0 : q ≠ 0)
    (hq : trace q = 0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ c t₀ : ℝ, 0 ≤ c ∧ 1 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t → 1 ≤ Real.log t → ∀ μ : ℝ, μ ≠ 0 →
      μ ^ 2 * t ≤ M →
      0 < chi q * ∑' x : ℤ, |(x : ℝ)| * ct q t x ∧
      exp (-(c * (μ ^ 2 * t + |μ| * Real.sqrt (t * Real.log t)))) * (1 - c / Real.sqrt t) -
          c / Real.sqrt t ≤
        wallTransfer q t μ / (μ * (chi q * ∑' x : ℤ, |(x : ℝ)| * ct q t x)) ∧
      wallTransfer q t μ / (μ * (chi q * ∑' x : ℤ, |(x : ℝ)| * ct q t x)) ≤
        exp (c * (|μ| * Real.sqrt (t * Real.log t))) * (1 + c / Real.sqrt t) := by
  obtain ⟨c, t₀, hc0, ht₀, hI⟩ := wall_interface hH h0 hq hM
  obtain ⟨t₁, ht₁, hS⟩ := bond_ge_sqrt hd hH h0 hq
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = 3 * c + c ^ 2 := ⟨_, rfl⟩
  have hc'0 : 0 ≤ c' := by rw [hc']; positivity
  have hcc' : c ≤ c' := by rw [hc']; nlinarith [sq_nonneg c]
  refine ⟨c', max (max t₀ t₁) (c' ^ 2), hc'0,
    ht₀.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro t ht hl μ hμ hm
  have ht₀' : t₀ ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have ht₁' : t₁ ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have htc : c' ^ 2 ≤ t := (le_max_right _ _).trans ht
  have ht1 : 1 ≤ t := ht₀.trans ht₀'
  have ht0 : 0 < t := by linarith
  obtain ⟨hU, hL⟩ := hI t ht₀' hl μ hμ hm
  have hSt := hS t ht₁'
  rw [← norm_Nt_sq hH h0 hq t, div_mul_eq_div_div]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ‖Nt q t‖ := ⟨_, rfl⟩
  obtain ⟨st, hst⟩ : ∃ st : ℝ, st = Real.sqrt t := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = |μ| * Real.sqrt (t * Real.log t) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = wallTransfer q t μ / μ := ⟨_, rfl⟩
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = μ ^ 2 * t := ⟨_, rfl⟩
  rw [← hr, ← hst, ← hθ, ← hp] at hU hL
  rw [← hmdef] at hL
  rw [← hr, ← hst] at hSt
  rw [← hr, ← hst, ← hθ, ← hmdef, ← hp]
  have hr0 : 0 ≤ r := by rw [hr]; exact norm_nonneg _
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hm0 : 0 ≤ m := by rw [hmdef]; positivity
  have hst1 : 1 ≤ st := by rw [hst]; exact Real.one_le_sqrt.2 ht1
  have hst0 : 0 < st := by linarith
  have hstc : c' ≤ st := by
    rw [hst]
    calc c' = Real.sqrt (c' ^ 2) := (Real.sqrt_sq hc'0).symm
      _ ≤ Real.sqrt t := Real.sqrt_le_sqrt htc
  have hr1 : 1 ≤ r := by
    by_contra hcon
    push_neg at hcon
    have := pow_lt_one₀ hr0 hcon (two_ne_zero)
    linarith
  have hr2 : 0 < r ^ 2 := by positivity
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = c / st := ⟨_, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x' : ℝ, x' = c' / st := ⟨_, rfl⟩
  rw [← hx] at hU hL
  rw [← hx']
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hxc : x ≤ c := by rw [hx]; exact div_le_self hc0 hst1
  have hxst : x * st = c := by rw [hx]; field_simp
  have hx'e : x' = 3 * x + c * x := by rw [hx', hx, hc']; ring
  have hx'1 : x' ≤ 1 := by rw [hx', div_le_one hst0]; exact hstc
  have hcx : 0 ≤ c * x := mul_nonneg hc0 hx0
  have hcr : c ≤ x * r ^ 2 := by
    rw [← hxst]; exact mul_le_mul_of_nonneg_left hSt hx0
  refine ⟨hr2, ?_, ?_⟩
  · -- lower bound
    rw [le_div_iff₀ hr2]
    have hF2 : exp (-(c' * (m + θ))) ≤ exp (-(c * m) - c * θ) := by
      apply exp_le_exp.2
      have h5 := mul_nonneg (sub_nonneg.2 hcc') (add_nonneg hm0 hθ0)
      have e5 : (c' - c) * (m + θ) = c' * (m + θ) - (c * m + c * θ) := by ring
      rw [e5] at h5
      linarith
    have hmax : r ^ 2 * (1 - 2 * x) ≤ (max (r - x) 0) ^ 2 := sq_max_sub_ge hr1 hx0
    have h1 : exp (-(c' * (m + θ))) * (1 - x') ≤ exp (-(c * m) - c * θ) * (1 - 2 * x) := by
      have hx1 : 0 ≤ 1 - x' := by linarith
      have hxx : 1 - x' ≤ 1 - 2 * x := by rw [hx'e]; linarith
      calc exp (-(c' * (m + θ))) * (1 - x') ≤ exp (-(c * m) - c * θ) * (1 - x') :=
            mul_le_mul_of_nonneg_right hF2 hx1
        _ ≤ exp (-(c * m) - c * θ) * (1 - 2 * x) :=
            mul_le_mul_of_nonneg_left hxx (exp_pos _).le
    have h2 : exp (-(c * m) - c * θ) * (r ^ 2 * (1 - 2 * x)) ≤
        exp (-(c * m) - c * θ) * (max (r - x) 0) ^ 2 :=
      mul_le_mul_of_nonneg_left hmax (exp_pos _).le
    have h3 : x * r ^ 2 ≤ x' * r ^ 2 :=
      mul_le_mul_of_nonneg_right (by rw [hx'e]; linarith) hr2.le
    have h4 := mul_le_mul_of_nonneg_right h1 hr2.le
    calc (exp (-(c' * (m + θ))) * (1 - x') - x') * r ^ 2
        = exp (-(c' * (m + θ))) * (1 - x') * r ^ 2 - x' * r ^ 2 := by ring
      _ ≤ exp (-(c * m) - c * θ) * (1 - 2 * x) * r ^ 2 - x * r ^ 2 := by linarith
      _ = exp (-(c * m) - c * θ) * (r ^ 2 * (1 - 2 * x)) - x * r ^ 2 := by ring
      _ ≤ exp (-(c * m) - c * θ) * (max (r - x) 0) ^ 2 - c := by linarith
      _ ≤ p := hL
  · -- upper bound
    rw [div_le_iff₀ hr2]
    have hE1 : 1 ≤ exp (c * θ) := one_le_exp (by positivity)
    have hEE : exp (c * θ) ≤ exp (c' * θ) := exp_le_exp.2 (mul_le_mul_of_nonneg_right hcc' hθ0)
    have h1 : (r + x) ^ 2 ≤ r ^ 2 * (1 + 2 * x + c * x) := sq_add_le_mul hr1 hx0 hxc
    have h3 : exp (c * θ) * (r + x) ^ 2 ≤ exp (c * θ) * (r ^ 2 * (1 + 2 * x + c * x)) :=
      mul_le_mul_of_nonneg_left h1 (exp_pos _).le
    have h4 : c ≤ exp (c * θ) * (x * r ^ 2) := by
      have h7 : 0 ≤ x * r ^ 2 := by positivity
      have h8 := mul_le_mul_of_nonneg_right hE1 h7
      rw [one_mul] at h8
      linarith
    calc p ≤ exp (c * θ) * (r + x) ^ 2 + c := hU
      _ ≤ exp (c * θ) * (r ^ 2 * (1 + 2 * x + c * x)) + exp (c * θ) * (x * r ^ 2) := by
          linarith
      _ = exp (c * θ) * (1 + x') * r ^ 2 := by rw [hx'e]; ring
      _ ≤ exp (c' * θ) * (1 + x') * r ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hEE (by rw [hx'e]; linarith)) hr2.le

/-! ### thm:wall (ii) -/

lemma exp_neg_two_le : exp (-2 : ℝ) ≤ 1 / 4 := by
  have h1 := quadratic_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num)
  have h2 : exp (-2 : ℝ) * exp 2 = 1 := by rw [← exp_add]; simp
  nlinarith [exp_pos (-2 : ℝ)]

/-- The error `c/√t` is small compared with `e^{-c(C² + C√(log t))}` for large `t`. -/
lemma strength_small {c C l sl st : ℝ} (hc0 : 0 ≤ c) (hC0 : 0 ≤ C) (hsl0 : 0 ≤ sl)
    (hsl2 : sl * sl = l) (hl3 : 16 * c ^ 2 * C ^ 2 ≤ l) (hl4 : 4 * (4 * c * exp (c * C ^ 2)) ≤ l)
    (hst : exp (l / 4) * exp (l / 4) = st) :
    c / st ≤ exp (-(c * (C ^ 2 + C * sl))) / 4 := by
  have hst0 : 0 < st := by rw [← hst]; positivity
  have hq1 : 4 * c * exp (c * C ^ 2) ≤ exp (l / 4) := by linarith [add_one_le_exp (l / 4)]
  have hq2 : exp (c * C * sl) ≤ exp (l / 4) := by
    apply exp_le_exp.2
    have h6 : 4 * c * C ≤ sl := by
      by_contra hcon
      push_neg at hcon
      have h7 : sl * sl < (4 * c * C) * (4 * c * C) :=
        mul_lt_mul'' hcon hcon hsl0 hsl0
      nlinarith
    have h8 := mul_nonneg (sub_nonneg.2 h6) hsl0
    nlinarith
  have hq4 : 4 * c * exp (c * C ^ 2) * exp (c * C * sl) ≤ st := by
    rw [← hst]; exact mul_le_mul hq1 hq2 (exp_pos _).le (exp_pos _).le
  have hq5 : exp (-(c * (C ^ 2 + C * sl))) * (exp (c * C ^ 2) * exp (c * C * sl)) = 1 := by
    rw [← exp_add, ← exp_add,
      show -(c * (C ^ 2 + C * sl)) + (c * C ^ 2 + c * C * sl) = 0 by ring, exp_zero]
  rw [div_le_iff₀ hst0]
  have h6 := mul_le_mul_of_nonneg_left hq4 (exp_pos (-(c * (C ^ 2 + C * sl)))).le
  have e : exp (-(c * (C ^ 2 + C * sl))) * (4 * c * exp (c * C ^ 2) * exp (c * C * sl)) =
      4 * c := by linear_combination (4 * c) * hq5
  linarith

/-- From the two-sided bound of `wall_master` to the bounds `e^{±C'√(log t)}`. -/
lemma strength_bounds {c C sl m θ x R : ℝ} (hc0 : 0 ≤ c) (hC0 : 0 ≤ C) (hsl1 : 1 ≤ sl)
    (hmM : m ≤ C ^ 2) (hθ : θ ≤ C * sl) (hxc : x ≤ c) (hxh : x ≤ 1 / 2)
    (hsmall : x ≤ exp (-(c * (C ^ 2 + C * sl))) / 4)
    (hLo : exp (-(c * (m + θ))) * (1 - x) - x ≤ R) (hUp : R ≤ exp (c * θ) * (1 + x)) :
    0 < R ∧ exp (-((c * C + c + 2 + c * C ^ 2) * sl)) ≤ R ∧
      R ≤ exp ((c * C + c + 2 + c * C ^ 2) * sl) := by
  obtain ⟨F₀, hF₀⟩ : ∃ F₀ : ℝ, F₀ = exp (-(c * (C ^ 2 + C * sl))) := ⟨_, rfl⟩
  rw [← hF₀] at hsmall
  have hF₀0 : 0 < F₀ := by rw [hF₀]; exact exp_pos _
  have hFm : F₀ ≤ exp (-(c * (m + θ))) := by
    rw [hF₀]
    apply exp_le_exp.2
    have := mul_le_mul_of_nonneg_left (add_le_add hmM hθ) hc0
    linarith
  have hRlow : F₀ / 4 ≤ R := by
    have h6 : F₀ * (1 / 2) ≤ exp (-(c * (m + θ))) * (1 - x) :=
      mul_le_mul hFm (by linarith) (by norm_num) (exp_pos _).le
    linarith
  have h7 : 0 ≤ c * C ^ 2 := by positivity
  have h8 : 0 ≤ c * C := by positivity
  have h9 := mul_nonneg hc0 (by linarith : (0 : ℝ) ≤ sl - 1)
  have h10 := mul_nonneg h7 (by linarith : (0 : ℝ) ≤ sl - 1)
  refine ⟨by linarith, ?_, ?_⟩
  · refine le_trans ?_ hRlow
    have h6 : exp (-((c * C + c + 2 + c * C ^ 2) * sl)) ≤ exp (-2) * F₀ := by
      rw [hF₀, ← exp_add]
      apply exp_le_exp.2
      nlinarith
    have h11 := mul_le_mul_of_nonneg_right exp_neg_two_le hF₀0.le
    linarith
  · refine hUp.trans ?_
    have h6 : exp (c * θ) ≤ exp (c * C * sl) := by
      apply exp_le_exp.2
      have := mul_le_mul_of_nonneg_left hθ hc0
      linarith
    have h11 : 1 + x ≤ exp c := by linarith [add_one_le_exp c]
    have h12 : 0 ≤ 1 + x := by
      have := mul_pos hF₀0 (exp_pos (c * (m + θ)))
      by_contra hcon
      push_neg at hcon
      have h13 : exp (-(c * (m + θ))) * (1 - x) - x ≤ exp (c * θ) * (1 + x) := hLo.trans hUp
      have h14 : exp (c * θ) * (1 + x) < 0 := mul_neg_of_pos_of_neg (exp_pos _) hcon
      have h15 : 0 < exp (-(c * (m + θ))) * (1 - x) := mul_pos (exp_pos _) (by linarith)
      linarith
    calc exp (c * θ) * (1 + x) ≤ exp (c * C * sl) * exp c :=
          mul_le_mul h6 h11 h12 (exp_pos _).le
      _ = exp (c * C * sl + c) := (exp_add _ _).symm
      _ ≤ exp ((c * C + c + 2 + c * C ^ 2) * sl) := by
          apply exp_le_exp.2
          nlinarith

/-- From the two-sided bound of `wall_master` to `|R - 1| ≤ e` for weak walls. -/
lemma ratio_bounds {c e m θ x R : ℝ} (he0 : 0 < e) (he1 : e ≤ 1) (hθ0 : 0 ≤ θ) (hm0 : 0 ≤ m)
    (hc0 : 0 ≤ c) (hcθ : c * θ ≤ e / 8) (hcm : c * m ≤ e / 8) (hx0 : 0 ≤ x) (hxe : x ≤ e / 8)
    (hLo : exp (-(c * (m + θ))) * (1 - x) - x ≤ R) (hUp : R ≤ exp (c * θ) * (1 + x)) :
    |R - 1| ≤ e := by
  rw [abs_le]
  constructor
  · have hexp : 1 - e / 4 ≤ exp (-(c * (m + θ))) := by
      have := add_one_le_exp (-(c * (m + θ)))
      linarith
    have h6 : (1 - e / 4) * (1 - e / 8) ≤ exp (-(c * (m + θ))) * (1 - x) :=
      mul_le_mul hexp (by linarith) (by linarith) (exp_pos _).le
    nlinarith
  · have hexp : exp (c * θ) ≤ 1 + e / 4 := by
      have h6 := add_one_le_exp (-(c * θ))
      have h7 : exp (-(c * θ)) * exp (c * θ) = 1 := by rw [← exp_add]; simp
      have h8 : 0 ≤ c * θ := by positivity
      have h10 : exp (c * θ) * (1 - c * θ) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right h6 (exp_pos (c * θ)).le
        nlinarith
      have h9 : exp (c * θ) * (1 - c * θ) ≤ (1 + 2 * (c * θ)) * (1 - c * θ) := by
        nlinarith
      have h11 := le_of_mul_le_mul_right h9 (by linarith : (0 : ℝ) < 1 - c * θ)
      linarith
    have h6 : exp (c * θ) * (1 + x) ≤ (1 + e / 4) * (1 + e / 8) :=
      mul_le_mul hexp (by linarith) (by linarith) (by linarith)
    nlinarith

/-- **thm:wall (ii)**.  For every `C` there are `C'` and `t₀` such that for
`t ≥ t₀` and `0 < |μ| ≤ C/√t`,
`e^{-C'√(log t)} ≤ 𝒫_μ(t)/(μ χ X_1(t)) ≤ e^{C'√(log t)}`, and in particular `𝒫_μ(t)/μ > 0`. -/
theorem wall_strength (hd : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ = q) (h0 : q ≠ 0)
    (hq : trace q = 0) (C : ℝ) :
    ∃ C' t₀ : ℝ, 0 ≤ C' ∧ 1 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t → ∀ μ : ℝ, μ ≠ 0 →
      |μ| ≤ C / Real.sqrt t →
      0 < chi q * ∑' x : ℤ, |(x : ℝ)| * ct q t x ∧
      0 < wallTransfer q t μ / μ ∧
      exp (-(C' * Real.sqrt (Real.log t))) ≤
        wallTransfer q t μ / (μ * (chi q * ∑' x : ℤ, |(x : ℝ)| * ct q t x)) ∧
      wallTransfer q t μ / (μ * (chi q * ∑' x : ℤ, |(x : ℝ)| * ct q t x)) ≤
        exp (C' * Real.sqrt (Real.log t)) := by
  obtain ⟨c, t₀, hc0, ht₀, hm⟩ := wall_master hd hH h0 hq (sq_nonneg C)
  refine ⟨c * |C| + c + 2 + c * C ^ 2, max (max t₀ (exp 1))
    (max (exp (16 * c ^ 2 * C ^ 2)) (max (exp (4 * (4 * c * exp (c * C ^ 2)))) (4 * c ^ 2))),
    by positivity, ht₀.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro t ht μ hμ hμC
  have h1 : t₀ ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have h2 : exp 1 ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have h3 : exp (16 * c ^ 2 * C ^ 2) ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have h4 : exp (4 * (4 * c * exp (c * C ^ 2))) ≤ t :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ht))
  have h5 : 4 * c ^ 2 ≤ t :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ht))
  have ht1 : 1 ≤ t := ht₀.trans h1
  have ht0 : 0 < t := by linarith
  have hl : 1 ≤ Real.log t := (Real.le_log_iff_exp_le ht0).2 h2
  have hl3 : 16 * c ^ 2 * C ^ 2 ≤ Real.log t := (Real.le_log_iff_exp_le ht0).2 h3
  have hl4 : 4 * (4 * c * exp (c * C ^ 2)) ≤ Real.log t := (Real.le_log_iff_exp_le ht0).2 h4
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  have hst1 : 1 ≤ Real.sqrt t := Real.one_le_sqrt.2 ht1
  have hμa : 0 < |μ| := abs_pos.2 hμ
  have hC0 : 0 ≤ C := by
    by_contra hneg
    push_neg at hneg
    have h6 : C / Real.sqrt t ≤ 0 := div_nonpos_of_nonpos_of_nonneg hneg.le hst.le
    linarith
  rw [abs_of_nonneg hC0]
  have hμst : |μ| * Real.sqrt t ≤ C := by rwa [le_div_iff₀ hst] at hμC
  have hmM : μ ^ 2 * t ≤ C ^ 2 := by
    have e : μ ^ 2 * t = (|μ| * Real.sqrt t) ^ 2 := by
      rw [mul_pow, sq_abs, Real.sq_sqrt ht0.le]
    rw [e]
    exact pow_le_pow_left₀ (by positivity) hμst 2
  obtain ⟨hS, hLo, hUp⟩ := hm t h1 hl μ hμ hmM
  have hsl1 : 1 ≤ Real.sqrt (Real.log t) := Real.one_le_sqrt.2 hl
  have hsl2 : Real.sqrt (Real.log t) * Real.sqrt (Real.log t) = Real.log t :=
    Real.mul_self_sqrt (by linarith)
  have hθ : |μ| * Real.sqrt (t * Real.log t) ≤ C * Real.sqrt (Real.log t) := by
    rw [Real.sqrt_mul ht0.le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hμst (by linarith)
  have hxc : c / Real.sqrt t ≤ c := div_le_self hc0 hst1
  have hxh : c / Real.sqrt t ≤ 1 / 2 := by
    rw [div_le_iff₀ hst]
    have h6 : 2 * c ≤ Real.sqrt t := by
      calc 2 * c = Real.sqrt ((2 * c) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt t := Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have hq3 : exp (Real.log t / 4) * exp (Real.log t / 4) = Real.sqrt t := by
    rw [← exp_add, show Real.log t / 4 + Real.log t / 4 = Real.log t / 2 by ring,
      Real.exp_half, Real.exp_log ht0]
  have hsmall := strength_small hc0 hC0 (by linarith) hsl2 hl3 hl4 hq3
  obtain ⟨hR0, hRl, hRu⟩ := strength_bounds hc0 hC0 hsl1 hmM hθ hxc hxh hsmall hLo hUp
  refine ⟨hS, ?_, hRl, hRu⟩
  have hPR : wallTransfer q t μ / μ = wallTransfer q t μ /
      (μ * (chi q * ∑' x : ℤ, |(x : ℝ)| * ct q t x)) *
        (chi q * ∑' x : ℤ, |(x : ℝ)| * ct q t x) := by
    rw [div_mul_eq_div_div, div_mul_cancel₀ _ hS.ne']
  rw [hPR]
  exact mul_pos hR0 hS

/-- **thm:wall (ii), weak walls**: if `|μ| √(t log(2 + t)) → 0` then
`𝒫_μ(t)/(μ χ X_1(t)) → 1`.  Uniform form: for every `ε > 0` there are `η > 0` and `t₀` such that
the ratio is within `ε` of `1` for all `t ≥ t₀` and `0 < |μ| √(t log(2 + t)) ≤ η`. -/
theorem wall_strength_ratio (hd : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ = q)
    (h0 : q ≠ 0) (hq : trace q = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ η t₀ : ℝ, 0 < η ∧ ∀ t : ℝ, t₀ ≤ t → ∀ μ : ℝ, μ ≠ 0 →
      |μ| * Real.sqrt (t * Real.log (2 + t)) ≤ η →
      |wallTransfer q t μ / (μ * (chi q * ∑' x : ℤ, |(x : ℝ)| * ct q t x)) - 1| ≤ ε := by
  obtain ⟨c, t₀, hc0, ht₀, hm⟩ := wall_master hd hH h0 hq zero_le_one
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = min ε 1 := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; exact lt_min hε one_pos
  have he1 : e ≤ 1 := by rw [he]; exact min_le_right _ _
  have heε : e ≤ ε := by rw [he]; exact min_le_left _ _
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = e / (8 * (c + 1)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηe : η * (8 * (c + 1)) = e := by rw [hη]; field_simp
  have hcη : c * η ≤ e / 8 := by nlinarith
  have hη1 : η ≤ 1 / 8 := by nlinarith
  refine ⟨η, max (max t₀ (exp 1)) ((8 * (c + 1) / e) ^ 2), hη0, ?_⟩
  intro t ht μ hμ hμη
  have h1 : t₀ ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have h2 : exp 1 ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have h3 : (8 * (c + 1) / e) ^ 2 ≤ t := (le_max_right _ _).trans ht
  have ht1 : 1 ≤ t := ht₀.trans h1
  have ht0 : 0 < t := by linarith
  have hl : 1 ≤ Real.log t := (Real.le_log_iff_exp_le ht0).2 h2
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  have hθ : |μ| * Real.sqrt (t * Real.log t) ≤ η := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (abs_nonneg μ)) hμη
    exact mul_le_mul_of_nonneg_left (Real.log_le_log ht0 (by linarith)) ht0.le
  have hθ0 : 0 ≤ |μ| * Real.sqrt (t * Real.log t) := by positivity
  have hm0 : 0 ≤ μ ^ 2 * t := by positivity
  have hmη : μ ^ 2 * t ≤ η := by
    have e1 : (|μ| * Real.sqrt (t * Real.log t)) ^ 2 = μ ^ 2 * t * Real.log t := by
      rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity), mul_assoc]
    have e2 : μ ^ 2 * t ≤ μ ^ 2 * t * Real.log t := le_mul_of_one_le_right hm0 hl
    have e3 := pow_le_pow_left₀ hθ0 hθ 2
    have e4 : η ^ 2 ≤ η := by nlinarith
    linarith
  obtain ⟨hS, hLo, hUp⟩ := hm t h1 hl μ hμ (by linarith)
  have hxe : c / Real.sqrt t ≤ e / 8 := by
    rw [div_le_iff₀ hst]
    have h4 : 8 * (c + 1) / e ≤ Real.sqrt t := by
      calc 8 * (c + 1) / e = Real.sqrt ((8 * (c + 1) / e) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt t := Real.sqrt_le_sqrt h3
    have h5 : e / 8 * (8 * (c + 1) / e) = c + 1 := by field_simp
    have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ e / 8)
    linarith
  have hcθ : c * (|μ| * Real.sqrt (t * Real.log t)) ≤ e / 8 :=
    (mul_le_mul_of_nonneg_left hθ hc0).trans hcη
  have hcm : c * (μ ^ 2 * t) ≤ e / 8 := (mul_le_mul_of_nonneg_left hmη hc0).trans hcη
  exact (ratio_bounds he0 he1 hθ0 hm0 hc0 hcθ hcm (by positivity) hxe hLo hUp).trans heε

/-! ### Consequences -/

lemma sqrt_le_Phi {l : ℝ} (hl : 1 ≤ l) : Real.sqrt l ≤ Phi l := by
  unfold Phi
  apply Real.sqrt_le_sqrt
  have h1 : 1 ≤ Real.log (2 + l) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_three]
  exact le_mul_of_one_le_right (by linarith) h1

lemma scaling_real {R S X T Φ sl χ c₀ Cb C' K : ℝ} (hχ : 0 < χ) (hc₀ : 0 < c₀) (hT : 0 < T)
    (hΦ : 0 ≤ Φ) (hslΦ : sl ≤ Φ) (hC' : 0 ≤ C') (hS : S = χ * X)
    (hXl : c₀ * T * exp (-Cb * Φ) ≤ X) (hXu : X ≤ Cb * T * exp (Cb * Φ))
    (hRl : exp (-(C' * sl)) ≤ R) (hRu : R ≤ exp (C' * sl))
    (hK : K = χ * |Cb| + (χ * c₀)⁻¹ + C' + |Cb| + 1) :
    K⁻¹ * T * exp (-(K * Φ)) ≤ R * S ∧ R * S ≤ K * T * exp (K * Φ) := by
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hXl
  have hCb : 0 < Cb := by
    by_contra hcon
    push_neg at hcon
    have h1 : Cb * (T * exp (Cb * Φ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcon (by positivity)
    rw [← mul_assoc] at h1
    linarith
  rw [abs_of_pos hCb] at hK
  have hinv : 0 < (χ * c₀)⁻¹ := by positivity
  have hχCb : 0 < χ * Cb := by positivity
  have hK0 : 0 < K := by rw [hK]; positivity
  have hK1 : χ * Cb ≤ K := by rw [hK]; linarith
  have hK2 : (χ * c₀)⁻¹ ≤ K := by rw [hK]; linarith
  have hK3 : C' + Cb ≤ K := by rw [hK]; linarith
  have hKinv : K⁻¹ ≤ χ * c₀ := by
    rw [inv_le_comm₀ hK0 (by positivity)]; exact hK2
  have hR0 : 0 < R := lt_of_lt_of_le (exp_pos _) hRl
  have hexp : C' * sl + Cb * Φ ≤ K * Φ := by
    have h1 := mul_le_mul_of_nonneg_left hslΦ hC'
    have h2 := mul_le_mul_of_nonneg_right hK3 hΦ
    linarith
  rw [hS]
  constructor
  · have h1 : exp (-(K * Φ)) ≤ exp (-(C' * sl)) * exp (-Cb * Φ) := by
      rw [← exp_add]; exact exp_le_exp.2 (by linarith)
    calc K⁻¹ * T * exp (-(K * Φ)) ≤ (χ * c₀) * T * (exp (-(C' * sl)) * exp (-Cb * Φ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hKinv hT.le) h1 (exp_pos _).le (by positivity)
      _ = exp (-(C' * sl)) * (χ * (c₀ * T * exp (-Cb * Φ))) := by ring
      _ ≤ R * (χ * X) :=
          mul_le_mul hRl (mul_le_mul_of_nonneg_left hXl hχ.le) (by positivity) hR0.le
  · have h1 : exp (C' * sl) * exp (Cb * Φ) ≤ exp (K * Φ) := by
      rw [← exp_add]; exact exp_le_exp.2 hexp
    calc R * (χ * X) ≤ exp (C' * sl) * (χ * (Cb * T * exp (Cb * Φ))) :=
          mul_le_mul hRu (mul_le_mul_of_nonneg_left hXu hχ.le) (by positivity) (exp_pos _).le
      _ = (χ * Cb) * T * (exp (C' * sl) * exp (Cb * Φ)) := by ring
      _ ≤ K * T * exp (K * Φ) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hK1 hT.le) h1 (by positivity) (by positivity)

/-- **thm:wall (ii), size of the transfer**: `𝒫_μ(t)/μ = t^{2/3} e^{O(Φ(log t))}`
uniformly in `0 < |μ| ≤ C/√t`. -/
theorem wall_strength_scaling (hd : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ = q)
    (h0 : q ≠ 0) (hq : trace q = 0) (C : ℝ) :
    ∃ K t₀ : ℝ, 0 < K ∧ 1 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t → ∀ μ : ℝ, μ ≠ 0 → |μ| ≤ C / Real.sqrt t →
      K⁻¹ * t ^ ((2 : ℝ) / 3) * exp (-(K * Phi (Real.log t))) ≤ wallTransfer q t μ / μ ∧
      wallTransfer q t μ / μ ≤ K * t ^ ((2 : ℝ) / 3) * exp (K * Phi (Real.log t)) := by
  obtain ⟨C', t₀, hC'0, ht₀, hw⟩ := wall_strength hd hH h0 hq C
  obtain ⟨c₀, Cb, tb, hc₀, hb⟩ := Kpz.Main.bond hd
  have hχ := chi_pos hH h0
  have hinv : 0 < (chi q * c₀)⁻¹ := by positivity
  refine ⟨chi q * |Cb| + (chi q * c₀)⁻¹ + C' + |Cb| + 1, max (max t₀ tb) (exp 1),
    by positivity, ht₀.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro t ht μ hμ hμC
  have h1 : t₀ ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have h2 : tb ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have h3 : exp 1 ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 < t := by linarith [ht₀.trans h1]
  have hl : 1 ≤ Real.log t := (Real.le_log_iff_exp_le ht0).2 h3
  obtain ⟨hS, -, hRl, hRu⟩ := hw t h1 μ hμ hμC
  obtain ⟨hXl, hXu⟩ := hb q hH h0 hq t h2
  have hPR : wallTransfer q t μ / μ = wallTransfer q t μ /
      (μ * (chi q * ∑' x : ℤ, |(x : ℝ)| * ct q t x)) *
        (chi q * ∑' x : ℤ, |(x : ℝ)| * ct q t x) := by
    rw [div_mul_eq_div_div, div_mul_cancel₀ _ hS.ne']
  rw [hPR]
  exact scaling_real hχ hc₀ (Real.rpow_pos_of_pos ht0 _) (Phi_nonneg _) (sqrt_le_Phi hl) hC'0 rfl
    hXl hXu hRl hRu rfl

/-- **thm:wall (ii), growth exponent**: `log(𝒫_μ(t)/μ)/log t → 2/3`, uniformly in
`0 < |μ| ≤ C/√t`. -/
theorem wall_strength_exponent (hd : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ = q)
    (h0 : q ≠ 0) (hq : trace q = 0) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t → ∀ μ : ℝ, μ ≠ 0 → |μ| ≤ C / Real.sqrt t →
      |Real.log (wallTransfer q t μ / μ) / Real.log t - 2 / 3| ≤ ε := by
  obtain ⟨K, t₀, hK0, ht₀, hsc⟩ := wall_strength_scaling hd hH h0 hq C
  obtain ⟨L₀, hL₀⟩ := Phi_little_o (ε := ε / (2 * K)) (by positivity)
  refine ⟨max t₀ (exp (max (max L₀ 1) (2 * |Real.log K| / ε))), fun t ht μ hμ hμC => ?_⟩
  have h1 : t₀ ≤ t := (le_max_left _ _).trans ht
  have h2 : exp (max (max L₀ 1) (2 * |Real.log K| / ε)) ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 < t := by linarith [ht₀.trans h1]
  have hl := (Real.le_log_iff_exp_le ht0).2 h2
  have hlL : L₀ ≤ Real.log t := (le_max_left _ _).trans ((le_max_left _ _).trans hl)
  have hl1 : 1 ≤ Real.log t := (le_max_right _ _).trans ((le_max_left _ _).trans hl)
  have hlK : 2 * |Real.log K| / ε ≤ Real.log t := (le_max_right _ _).trans hl
  have hl0 : 0 < Real.log t := by linarith
  obtain ⟨hlo, hup⟩ := hsc t h1 μ hμ hμC
  have hT : 0 < t ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos ht0 _
  have hlow0 : 0 < K⁻¹ * t ^ ((2 : ℝ) / 3) * exp (-(K * Phi (Real.log t))) := by positivity
  have hp0 : 0 < wallTransfer q t μ / μ := lt_of_lt_of_le hlow0 hlo
  have e1 : Real.log (K⁻¹ * t ^ ((2 : ℝ) / 3) * exp (-(K * Phi (Real.log t)))) =
      -Real.log K + 2 / 3 * Real.log t - K * Phi (Real.log t) := by
    rw [Real.log_mul (by positivity) (exp_pos _).ne', Real.log_mul (by positivity) hT.ne',
      Real.log_inv, Real.log_exp, Real.log_rpow ht0]
    ring
  have e2 : Real.log (K * t ^ ((2 : ℝ) / 3) * exp (K * Phi (Real.log t))) =
      Real.log K + 2 / 3 * Real.log t + K * Phi (Real.log t) := by
    rw [Real.log_mul (by positivity) (exp_pos _).ne', Real.log_mul hK0.ne' hT.ne',
      Real.log_exp, Real.log_rpow ht0]
  have h3 := Real.log_le_log hlow0 hlo
  have h4 := Real.log_le_log hp0 hup
  rw [e1] at h3
  rw [e2] at h4
  have h5 := hL₀ (Real.log t) hlL
  have h6 : K * Phi (Real.log t) ≤ ε / 2 * Real.log t := by
    have := mul_le_mul_of_nonneg_left h5 hK0.le
    have e : K * (ε / (2 * K) * Real.log t) = ε / 2 * Real.log t := by field_simp
    linarith
  have h7 : |Real.log K| ≤ ε / 2 * Real.log t := by
    rw [div_le_iff₀ hε] at hlK
    linarith
  have h8 := abs_le.1 h7
  have key : |Real.log (wallTransfer q t μ / μ) - 2 / 3 * Real.log t| ≤ ε * Real.log t :=
    abs_le.2 ⟨by linarith [le_abs_self (Real.log K), neg_abs_le (Real.log K)],
      by linarith [le_abs_self (Real.log K), neg_abs_le (Real.log K)]⟩
  have e3 : Real.log (wallTransfer q t μ / μ) / Real.log t - 2 / 3 =
      (Real.log (wallTransfer q t μ / μ) - 2 / 3 * Real.log t) / Real.log t := by
    field_simp
  rw [e3, abs_div, abs_of_pos hl0, div_le_iff₀ hl0]
  exact key

end Kpz.Experiment
