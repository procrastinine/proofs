import Kpz.Experiment.TransferFourth
import Kpz.Experiment.MomentInequalities
import Kpz.Experiment.CountingMomentsVariance
import Kpz.Transport.Exponents
import Kpz.Main

/-!
# Size of the transferred charge

thm:transfer-moments for the transfer `J(t)` of a nonzero traceless Hermitian
charge `q` through the bond `(0,1)` of the infinite permutation chain, measured by two projective
measurements in the tracial state (`transferLaw`).

* `transfer_moments`: there are `C, c > 0` and `t₀` such that for `t ≥ t₀`
  (i) `c t^{2/3} e^{-CΦ} ≤ E J² = χ X₁(t)` and `E J⁴ ≤ C t^{4/3} e^{CΦ}`,
  (ii) `c t^{p/3} e^{-CΦ} ≤ E|J|^p ≤ C t^{p/3} e^{CΦ}` for every `0 < p ≤ 4`,
  and, for every `0 < δ < 1/3`, (iii) `P(W_t) ≥ c e^{-CΦ}` for `t ≥ t₁(δ)`, where
  `W_t = {t^{1/3-δ} < |J(t)| < t^{1/3+δ}}` and `Φ = Φ(log t)`;
* `transfer_moment_exponent`: `log E|J(t)|^p / log t → p/3` (ii);
* `transfer_window_carries_variance`: `E[J²; W_t] / E J² → 1` (iii);
* `transfer_window_prob_superpolynomial`: `t^β P(W_t) → ∞` for every `β > 0` (iii).

In (iii) the manuscript's quantifiers give one `t₀` for all `δ`; the bound `P(W_t) ≥ c e^{-CΦ}`
can only hold from a time `t₁(δ)` on, because at a fixed time the window shrinks to the two points
`|J| = t^{1/3}` as `δ → 0`.  The constants `C, c` do not depend on `δ`.

The finite-volume clause after (iii) is in `Kpz/Experiment/TransferFinite.lean`.
-/
noncomputable section
open Matrix Finset MeasureTheory Filter
open scoped Topology NNReal
namespace Kpz.Experiment

open Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Lax Kpz.Transport

/-- `e^{aΦ(log t)} ≤ t^η` for large `t`: the correction `e^{CΦ(log t)}` is subpolynomial. -/
lemma exp_Phi_le_rpow {a η : ℝ} (ha : 0 ≤ a) (hη : 0 < η) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ t : ℝ, T ≤ t → Real.exp (a * Phi (Real.log t)) ≤ t ^ η := by
  obtain ⟨L₀, hL⟩ := Phi_little_o (ε := η / (a + 1)) (by positivity)
  refine ⟨Real.exp (max L₀ 0), Real.one_le_exp (le_max_right _ _), fun t ht => ?_⟩
  have ht0 : 0 < t := (Real.exp_pos _).trans_le ht
  have hlog : max L₀ 0 ≤ Real.log t := (Real.le_log_iff_exp_le ht0).2 ht
  have h1 := hL (Real.log t) ((le_max_left _ _).trans hlog)
  have h0 : 0 ≤ Real.log t := (le_max_right _ _).trans hlog
  rw [Real.rpow_def_of_pos ht0]
  apply Real.exp_le_exp.mpr
  have h2 : a * Phi (Real.log t) ≤ a * (η / (a + 1) * Real.log t) :=
    mul_le_mul_of_nonneg_left h1 ha
  have h3 : a * (η / (a + 1) * Real.log t) = (a / (a + 1)) * (η * Real.log t) := by field_simp
  have h4 : a / (a + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h5 : (a / (a + 1)) * (η * Real.log t) ≤ 1 * (η * Real.log t) :=
    mul_le_mul_of_nonneg_right h4 (by positivity)
  linarith

/-- The two-sided bound on `E|J|^p` from the bounds on `E J²` and `E J⁴` and the moment
inequalities (proof of thm:transfer-moments), for real numbers. -/
lemma moments_sandwich {m2 m4 mp c2 C2 C4 t F p : ℝ} (hc2 : 0 < c2) (hc21 : c2 ≤ 1)
    (hC2 : 0 ≤ C2) (hC4 : 1 ≤ C4) (ht : 1 ≤ t) (hF : 0 ≤ F) (hp0 : 0 < p) (hp4 : p ≤ 4)
    (h2 : c2 * t ^ ((2 : ℝ) / 3) * Real.exp (-C2 * F) ≤ m2)
    (h4 : m4 ≤ C4 * t ^ ((4 : ℝ) / 3) * Real.exp (C4 * F)) (hm4 : 0 ≤ m4) (hmp : 0 ≤ mp)
    (hup : mp ≤ m4 ^ (p / 4)) (hlow1 : 2 ≤ p → m2 ^ (p / 2) ≤ mp)
    (hlow2 : p < 2 → m2 ^ 2 ≤ mp * m4 ^ ((4 - p) / 4)) :
    c2 ^ 2 / (4 * C4) * t ^ (p / 3) * Real.exp (-(2 * C2 + C4) * F) ≤ mp ∧
      mp ≤ (2 * C2 + C4) * t ^ (p / 3) * Real.exp ((2 * C2 + C4) * F) := by
  have ht0 : 0 < t := by linarith
  have hC40 : 0 < C4 := by linarith
  have hCF : 0 ≤ C4 * F := mul_nonneg hC40.le hF
  have hC2F : 0 ≤ C2 * F := mul_nonneg hC2 hF
  have hpow : ∀ e : ℝ, 0 ≤ e → e ≤ 1 →
      (C4 * t ^ ((4 : ℝ) / 3) * Real.exp (C4 * F)) ^ e ≤
        C4 * t ^ ((4 : ℝ) / 3 * e) * Real.exp (C4 * F) := by
    intro e he0 he1
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul ht0.le, ← Real.exp_mul]
    have h1 : C4 ^ e ≤ C4 := by
      have := Real.rpow_le_rpow_of_exponent_le hC4 he1
      rwa [Real.rpow_one] at this
    have h3 : Real.exp (C4 * F * e) ≤ Real.exp (C4 * F) := Real.exp_le_exp.mpr (by nlinarith)
    have h5 : 0 ≤ t ^ ((4 : ℝ) / 3 * e) := by positivity
    calc C4 ^ e * t ^ ((4 : ℝ) / 3 * e) * Real.exp (C4 * F * e)
        ≤ C4 * t ^ ((4 : ℝ) / 3 * e) * Real.exp (C4 * F * e) := by gcongr
      _ ≤ _ := by gcongr
  have hupper : mp ≤ (2 * C2 + C4) * t ^ (p / 3) * Real.exp ((2 * C2 + C4) * F) := by
    have h1 : m4 ^ (p / 4) ≤ (C4 * t ^ ((4 : ℝ) / 3) * Real.exp (C4 * F)) ^ (p / 4) :=
      Real.rpow_le_rpow hm4 h4 (by positivity)
    have h3 := hpow (p / 4) (by positivity) (by linarith)
    rw [show (4 : ℝ) / 3 * (p / 4) = p / 3 by ring] at h3
    have h5 : Real.exp (C4 * F) ≤ Real.exp ((2 * C2 + C4) * F) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h6 : 0 ≤ t ^ (p / 3) := by positivity
    calc mp ≤ C4 * t ^ (p / 3) * Real.exp (C4 * F) := hup.trans (h1.trans h3)
      _ ≤ (2 * C2 + C4) * t ^ (p / 3) * Real.exp ((2 * C2 + C4) * F) := by
          gcongr
          linarith
  have hlb0 : 0 < c2 * t ^ ((2 : ℝ) / 3) * Real.exp (-C2 * F) := by positivity
  have hX : c2 ^ 2 / (4 * C4) * t ^ (p / 3) * Real.exp (-(2 * C2 + C4) * F) ≤
      c2 ^ 2 / C4 * t ^ (p / 3) * Real.exp (-(2 * C2 + C4) * F) := by
    have h1 : c2 ^ 2 / (4 * C4) ≤ c2 ^ 2 / C4 :=
      div_le_div_of_nonneg_left (sq_nonneg c2) hC40 (by linarith)
    gcongr
  refine ⟨?_, hupper⟩
  rcases le_or_gt 2 p with hp2 | hp2
  · have h1 : (c2 * t ^ ((2 : ℝ) / 3) * Real.exp (-C2 * F)) ^ (p / 2) ≤ m2 ^ (p / 2) :=
      Real.rpow_le_rpow hlb0.le h2 (by positivity)
    have h3 : (c2 * t ^ ((2 : ℝ) / 3) * Real.exp (-C2 * F)) ^ (p / 2) =
        c2 ^ (p / 2) * t ^ (p / 3) * Real.exp (-C2 * F * (p / 2)) := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul ht0.le, ← Real.exp_mul, show (2 : ℝ) / 3 * (p / 2) = p / 3 by ring]
    have h5 : c2 ^ (2 : ℝ) ≤ c2 ^ (p / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hc2 hc21 (by linarith)
    rw [Real.rpow_two] at h5
    have h6 : Real.exp (-(2 * C2 + C4) * F) ≤ Real.exp (-C2 * F * (p / 2)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h7 : c2 ^ 2 / (4 * C4) ≤ c2 ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg c2]
    have h8 : 0 ≤ t ^ (p / 3) := by positivity
    calc c2 ^ 2 / (4 * C4) * t ^ (p / 3) * Real.exp (-(2 * C2 + C4) * F)
        ≤ c2 ^ 2 * t ^ (p / 3) * Real.exp (-(2 * C2 + C4) * F) := by gcongr
      _ ≤ c2 ^ (p / 2) * t ^ (p / 3) * Real.exp (-C2 * F * (p / 2)) := by gcongr
      _ = (c2 * t ^ ((2 : ℝ) / 3) * Real.exp (-C2 * F)) ^ (p / 2) := h3.symm
      _ ≤ mp := h1.trans (hlow1 hp2)
  · have he0 : 0 ≤ (4 - p) / 4 := by linarith
    have he1 : (4 - p) / 4 ≤ 1 := by linarith
    have hZ0 : 0 < C4 * t ^ ((4 : ℝ) / 3 * ((4 - p) / 4)) * Real.exp (C4 * F) := by positivity
    have h1 : m4 ^ ((4 - p) / 4) ≤ C4 * t ^ ((4 : ℝ) / 3 * ((4 - p) / 4)) * Real.exp (C4 * F) :=
      (Real.rpow_le_rpow hm4 h4 he0).trans (hpow _ he0 he1)
    have h3 : (c2 * t ^ ((2 : ℝ) / 3) * Real.exp (-C2 * F)) ^ 2 ≤
        mp * (C4 * t ^ ((4 : ℝ) / 3 * ((4 - p) / 4)) * Real.exp (C4 * F)) := by
      calc (c2 * t ^ ((2 : ℝ) / 3) * Real.exp (-C2 * F)) ^ 2 ≤ m2 ^ 2 :=
            pow_le_pow_left₀ hlb0.le h2 2
        _ ≤ mp * m4 ^ ((4 - p) / 4) := hlow2 hp2
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hmp
    have e1 : t ^ (p / 3) * t ^ ((4 : ℝ) / 3 * ((4 - p) / 4)) = (t ^ ((2 : ℝ) / 3)) ^ 2 := by
      rw [← Real.rpow_add ht0, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
      congr 1
      push_cast
      ring
    have e2 : Real.exp (-(2 * C2 + C4) * F) * Real.exp (C4 * F) = Real.exp (-C2 * F) ^ 2 := by
      rw [← Real.exp_add, sq, ← Real.exp_add]
      congr 1
      ring
    have h5 : c2 ^ 2 / C4 * t ^ (p / 3) * Real.exp (-(2 * C2 + C4) * F) *
        (C4 * t ^ ((4 : ℝ) / 3 * ((4 - p) / 4)) * Real.exp (C4 * F)) =
        (c2 * t ^ ((2 : ℝ) / 3) * Real.exp (-C2 * F)) ^ 2 := by
      calc c2 ^ 2 / C4 * t ^ (p / 3) * Real.exp (-(2 * C2 + C4) * F) *
            (C4 * t ^ ((4 : ℝ) / 3 * ((4 - p) / 4)) * Real.exp (C4 * F))
          = c2 ^ 2 * (t ^ (p / 3) * t ^ ((4 : ℝ) / 3 * ((4 - p) / 4))) *
              (Real.exp (-(2 * C2 + C4) * F) * Real.exp (C4 * F)) := by field_simp
        _ = _ := by rw [e1, e2]; ring
    exact hX.trans (le_of_mul_le_mul_right (h5.le.trans h3) hZ0)

section prob
variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

/-- The moment inequalities used for (ii) (proof of thm:transfer-moments): Lyapunov's inequality for the upper bound
and for `2 ≤ p ≤ 4`, and Cauchy--Schwarz with Lyapunov for `0 < p < 2`. -/
lemma abs_moment_inequalities (hi4 : Integrable (fun x : ℝ => x ^ 4) ν) {p : ℝ} (hp0 : 0 < p)
    (hp4 : p ≤ 4) :
    Integrable (fun x : ℝ => |x| ^ p) ν ∧
      ∫ x, |x| ^ p ∂ν ≤ (∫ x, x ^ 4 ∂ν) ^ (p / 4) ∧
      (2 ≤ p → (∫ x, x ^ 2 ∂ν) ^ (p / 2) ≤ ∫ x, |x| ^ p ∂ν) ∧
      (p < 2 → (∫ x, x ^ 2 ∂ν) ^ 2 ≤ (∫ x, |x| ^ p ∂ν) * (∫ x, x ^ 4 ∂ν) ^ ((4 - p) / 4)) := by
  have hi4' : Integrable (fun x : ℝ => |x| ^ (4 : ℝ)) ν := by simpa only [abs_rpow_four] using hi4
  have hip := integrable_abs_rpow_of_le ν hp0.le hp4 hi4'
  have hmp0 : 0 ≤ ∫ x, |x| ^ p ∂ν := integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg x) p
  have hm20 : 0 ≤ ∫ x, x ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg x
  refine ⟨hip, ?_, ?_, ?_⟩
  · have h := lyapunov_abs_rpow ν hp0 hp4 hi4'
    simpa only [abs_rpow_four] using h
  · intro hp2
    have h := lyapunov_abs_rpow ν (by norm_num : (0 : ℝ) < 2) hp2 hip
    simp only [abs_rpow_two] at h
    calc (∫ x, x ^ 2 ∂ν) ^ (p / 2) ≤ ((∫ x, |x| ^ p ∂ν) ^ (2 / p)) ^ (p / 2) :=
          Real.rpow_le_rpow hm20 h (by positivity)
      _ = ∫ x, |x| ^ p ∂ν := by
          rw [← Real.rpow_mul hmp0, show 2 / p * (p / 2) = 1 by field_simp, Real.rpow_one]
  · intro hp2
    have hq0 : 0 < 4 - p := by linarith
    have hiq := integrable_abs_rpow_of_le ν hq0.le (by linarith : 4 - p ≤ 4) hi4'
    have hf2 : ∀ x : ℝ, (|x| ^ (p / 2)) ^ 2 = |x| ^ p := fun x => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]
      congr 1
      push_cast
      ring
    have hg2 : ∀ x : ℝ, (|x| ^ (2 - p / 2)) ^ 2 = |x| ^ (4 - p) := fun x => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]
      congr 1
      push_cast
      ring
    have hfg : ∀ x : ℝ, |x| ^ (p / 2) * |x| ^ (2 - p / 2) = x ^ 2 := fun x => by
      rw [← Real.rpow_add' (abs_nonneg x) (by norm_num), show p / 2 + (2 - p / 2) = 2 by ring,
        abs_rpow_two]
    have hi2 : Integrable (fun x : ℝ => x ^ 2) ν := by
      have := integrable_abs_rpow_of_le ν (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 4) hi4'
      simpa only [abs_rpow_two] using this
    have hcs := integral_mul_sq_le ν (f := fun x : ℝ => |x| ^ (p / 2))
      (g := fun x : ℝ => |x| ^ (2 - p / 2)) (by simpa only [hf2] using hip)
      (by simpa only [hg2] using hiq) (by simpa only [hfg] using hi2)
    simp only [hf2, hg2, hfg] at hcs
    have hl := lyapunov_abs_rpow ν hq0 (by linarith : 4 - p ≤ 4) hi4'
    simp only [abs_rpow_four] at hl
    exact hcs.trans (mul_le_mul_of_nonneg_left hl hmp0)

end prob

/-- The window `W_t = {t^{1/3-δ} < |x| < t^{1/3+δ}}` of thm:transfer-moments (iii). -/
def transferWindow (δ t : ℝ) : Set ℝ :=
  {x : ℝ | t ^ ((1 : ℝ) / 3 - δ) < |x| ∧ |x| < t ^ ((1 : ℝ) / 3 + δ)}

section window
variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

/-- The part of the second moment outside the window (proof of thm:transfer-moments): if `E X² ≥ c₂ t^{2/3} e^{-C₂F}`,
`E X⁴ ≤ C₄ t^{4/3} e^{C₄F}` and `e^{(C₄+C₂)F} ≤ t^δ`, then
`(1 - (2C₄/c₂) t^{-δ}) E X² ≤ E[X²; W_t] ≤ E X²`. -/
lemma window_ratio (hi2 : Integrable (fun x : ℝ => x ^ 2) ν)
    (hi4 : Integrable (fun x : ℝ => x ^ 4) ν) {c2 C2 C4 t F δ : ℝ} (hc2 : 0 < c2)
    (hC4 : 1 ≤ C4) (ht : 1 ≤ t) (hF : 0 ≤ F)
    (h2 : c2 * t ^ ((2 : ℝ) / 3) * Real.exp (-C2 * F) ≤ ∫ x, x ^ 2 ∂ν)
    (h4 : ∫ x, x ^ 4 ∂ν ≤ C4 * t ^ ((4 : ℝ) / 3) * Real.exp (C4 * F))
    (hs : Real.exp ((C4 + C2) * F) ≤ t ^ δ) :
    (1 - 2 * C4 / c2 * t ^ (-δ)) * ∫ x, x ^ 2 ∂ν ≤ ∫ x in transferWindow δ t, x ^ 2 ∂ν ∧
      ∫ x in transferWindow δ t, x ^ 2 ∂ν ≤ ∫ x, x ^ 2 ∂ν := by
  have ht0 : 0 < t := by linarith
  have hC40 : 0 < C4 := by linarith
  refine ⟨?_, setIntegral_le_integral hi2 (ae_of_all _ fun x => sq_nonneg x)⟩
  have hb : 0 < t ^ ((1 : ℝ) / 3 + δ) := by positivity
  have hw := window_second_moment ν hi2 hi4 (t ^ ((1 : ℝ) / 3 - δ)) hb
  change _ ≤ ∫ x in transferWindow δ t, x ^ 2 ∂ν at hw
  have ea : (t ^ ((1 : ℝ) / 3 - δ)) ^ 2 = t ^ ((2 : ℝ) / 3 - δ) * t ^ (-δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]
    congr 1
    push_cast
    ring
  have eb : (t ^ ((1 : ℝ) / 3 + δ)) ^ 2 = t ^ ((2 : ℝ) / 3 + 2 * δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    congr 1
    push_cast
    ring
  have e4 : t ^ ((4 : ℝ) / 3) / t ^ ((2 : ℝ) / 3 + 2 * δ) = t ^ ((2 : ℝ) / 3 - δ) * t ^ (-δ) := by
    rw [← Real.rpow_sub ht0, ← Real.rpow_add ht0]
    congr 1
    ring
  have hE1 : 1 ≤ Real.exp (C4 * F) := Real.one_le_exp (mul_nonneg hC40.le hF)
  have hE : Real.exp (C4 * F) ≤ t ^ δ * Real.exp (-C2 * F) := by
    have : Real.exp (C4 * F) = Real.exp ((C4 + C2) * F) * Real.exp (-C2 * F) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le
  have hP : 0 < t ^ ((2 : ℝ) / 3 - δ) * t ^ (-δ) := by positivity
  -- the mass outside the window
  have hout : (t ^ ((1 : ℝ) / 3 - δ)) ^ 2 + (∫ x, x ^ 4 ∂ν) / (t ^ ((1 : ℝ) / 3 + δ)) ^ 2 ≤
      2 * C4 / c2 * t ^ (-δ) * ∫ x, x ^ 2 ∂ν := by
    have h1 : (∫ x, x ^ 4 ∂ν) / (t ^ ((1 : ℝ) / 3 + δ)) ^ 2 ≤
        C4 * Real.exp (C4 * F) * (t ^ ((2 : ℝ) / 3 - δ) * t ^ (-δ)) := by
      rw [eb, ← e4, div_le_iff₀ (by positivity)]
      calc ∫ x, x ^ 4 ∂ν ≤ C4 * t ^ ((4 : ℝ) / 3) * Real.exp (C4 * F) := h4
        _ = _ := by field_simp
    have h3 : (t ^ ((1 : ℝ) / 3 - δ)) ^ 2 ≤
        C4 * Real.exp (C4 * F) * (t ^ ((2 : ℝ) / 3 - δ) * t ^ (-δ)) := by
      rw [ea]
      have : 1 ≤ C4 * Real.exp (C4 * F) := by nlinarith
      nlinarith
    have h5 : 2 * (C4 * Real.exp (C4 * F) * (t ^ ((2 : ℝ) / 3 - δ) * t ^ (-δ))) ≤
        2 * C4 / c2 * t ^ (-δ) * (c2 * t ^ ((2 : ℝ) / 3) * Real.exp (-C2 * F)) := by
      have e : 2 * C4 / c2 * t ^ (-δ) * (c2 * t ^ ((2 : ℝ) / 3) * Real.exp (-C2 * F)) =
          2 * (C4 * (t ^ ((2 : ℝ) / 3 - δ) * t ^ (-δ)) * (t ^ δ * Real.exp (-C2 * F))) := by
        have e' : t ^ ((2 : ℝ) / 3) = t ^ ((2 : ℝ) / 3 - δ) * t ^ δ := by
          rw [← Real.rpow_add ht0]; congr 1; ring
        rw [e']
        field_simp
      rw [e]
      have h6 := mul_le_mul_of_nonneg_left hE
        (mul_nonneg hC40.le hP.le : 0 ≤ C4 * (t ^ ((2 : ℝ) / 3 - δ) * t ^ (-δ)))
      linarith
    have h7 : 2 * C4 / c2 * t ^ (-δ) * (c2 * t ^ ((2 : ℝ) / 3) * Real.exp (-C2 * F)) ≤
        2 * C4 / c2 * t ^ (-δ) * ∫ x, x ^ 2 ∂ν :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  linarith

/-- The probability of the window (proof of thm:transfer-moments): if moreover `t^δ ≥ 4C₄/c₂`, then
`P(W_t) ≥ (c₂²/(4C₄)) e^{-(2C₂+C₄)F}`. -/
lemma window_prob (hi2 : Integrable (fun x : ℝ => x ^ 2) ν)
    (hi4 : Integrable (fun x : ℝ => x ^ 4) ν) {c2 C2 C4 t F δ : ℝ} (hc2 : 0 < c2)
    (hC4 : 1 ≤ C4) (ht : 1 ≤ t) (hF : 0 ≤ F)
    (h2 : c2 * t ^ ((2 : ℝ) / 3) * Real.exp (-C2 * F) ≤ ∫ x, x ^ 2 ∂ν)
    (h4 : ∫ x, x ^ 4 ∂ν ≤ C4 * t ^ ((4 : ℝ) / 3) * Real.exp (C4 * F))
    (hs : Real.exp ((C4 + C2) * F) ≤ t ^ δ) (hbig : 4 * C4 / c2 ≤ t ^ δ) :
    c2 ^ 2 / (4 * C4) * Real.exp (-(2 * C2 + C4) * F) ≤ ν.real (transferWindow δ t) := by
  have ht0 : 0 < t := by linarith
  have hC40 : 0 < C4 := by linarith
  have hlb0 : 0 < c2 * t ^ ((2 : ℝ) / 3) * Real.exp (-C2 * F) := by positivity
  obtain ⟨hr, -⟩ := window_ratio ν hi2 hi4 hc2 hC4 ht hF h2 h4 hs
  have htδ : 0 < t ^ δ := by positivity
  have hhalf : 2 * C4 / c2 * t ^ (-δ) ≤ 1 / 2 := by
    rw [Real.rpow_neg ht0.le, ← div_eq_mul_inv, div_le_iff₀ htδ]
    have : 2 * C4 / c2 = (4 * C4 / c2) / 2 := by ring
    linarith
  have hm2 : 0 ≤ ∫ x, x ^ 2 ∂ν := hlb0.le.trans h2
  have hI : (c2 * t ^ ((2 : ℝ) / 3) * Real.exp (-C2 * F)) / 2 ≤
      ∫ x in transferWindow δ t, x ^ 2 ∂ν := by
    have h1 : (1 / 2 : ℝ) * ∫ x, x ^ 2 ∂ν ≤ (1 - 2 * C4 / c2 * t ^ (-δ)) * ∫ x, x ^ 2 ∂ν :=
      mul_le_mul_of_nonneg_right (by linarith) hm2
    linarith
  have hcs := window_prob_lower ν hi4 (measurableSet_window (t ^ ((1 : ℝ) / 3 - δ))
    (t ^ ((1 : ℝ) / 3 + δ)))
  change (∫ x in transferWindow δ t, x ^ 2 ∂ν) ^ 2 ≤ _ * ν.real (transferWindow δ t) at hcs
  have hP0 : 0 ≤ ν.real (transferWindow δ t) := measureReal_nonneg
  have h5 : ((c2 * t ^ ((2 : ℝ) / 3) * Real.exp (-C2 * F)) / 2) ^ 2 ≤
      (C4 * t ^ ((4 : ℝ) / 3) * Real.exp (C4 * F)) * ν.real (transferWindow δ t) :=
    calc ((c2 * t ^ ((2 : ℝ) / 3) * Real.exp (-C2 * F)) / 2) ^ 2
        ≤ (∫ x in transferWindow δ t, x ^ 2 ∂ν) ^ 2 := pow_le_pow_left₀ (by positivity) hI 2
      _ ≤ (∫ x, x ^ 4 ∂ν) * ν.real (transferWindow δ t) := hcs
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 hP0
  have hZ0 : 0 < C4 * t ^ ((4 : ℝ) / 3) * Real.exp (C4 * F) := by positivity
  have e : c2 ^ 2 / (4 * C4) * Real.exp (-(2 * C2 + C4) * F) *
      (C4 * t ^ ((4 : ℝ) / 3) * Real.exp (C4 * F)) =
      ((c2 * t ^ ((2 : ℝ) / 3) * Real.exp (-C2 * F)) / 2) ^ 2 := by
    have e1 : t ^ ((4 : ℝ) / 3) = (t ^ ((2 : ℝ) / 3)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
      congr 1
      norm_num
    have e2 : Real.exp (-(2 * C2 + C4) * F) * Real.exp (C4 * F) = Real.exp (-C2 * F) ^ 2 := by
      rw [← Real.exp_add, sq, ← Real.exp_add]
      congr 1
      ring
    calc c2 ^ 2 / (4 * C4) * Real.exp (-(2 * C2 + C4) * F) *
          (C4 * t ^ ((4 : ℝ) / 3) * Real.exp (C4 * F))
        = c2 ^ 2 / 4 * t ^ ((4 : ℝ) / 3) *
            (Real.exp (-(2 * C2 + C4) * F) * Real.exp (C4 * F)) := by field_simp
      _ = _ := by rw [e1, e2]; ring
  refine le_of_mul_le_mul_right ?_ hZ0
  rw [e]
  linarith [mul_comm (C4 * t ^ ((4 : ℝ) / 3) * Real.exp (C4 * F)) (ν.real (transferWindow δ t))]

end window

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- The two inputs of thm:transfer-moments with normalized constants: the lower bound of thm:bond
for `E J² = χ X₁` and the fourth-moment bound. -/
theorem transfer_core (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) :
    ∃ c2 C2 C4 t₀ : ℝ, 0 < c2 ∧ c2 ≤ 1 ∧ 0 ≤ C2 ∧ 1 ≤ C4 ∧ Real.exp 1 ≤ t₀ ∧
      ∀ (t : ℝ) (ht : 0 ≤ t), t₀ ≤ t →
        Integrable (fun x : ℝ => x ^ 2) (transferLaw hH h0 htr t ht : Measure ℝ) ∧
        Integrable (fun x : ℝ => x ^ 4) (transferLaw hH h0 htr t ht : Measure ℝ) ∧
        ∫ x, x ^ 2 ∂(transferLaw hH h0 htr t ht : Measure ℝ) =
          chi q * ∑' x : ℤ, |(x : ℝ)| * ct q t x ∧
        c2 * t ^ ((2 : ℝ) / 3) * Real.exp (-C2 * Phi (Real.log t)) ≤
          ∫ x, x ^ 2 ∂(transferLaw hH h0 htr t ht : Measure ℝ) ∧
        ∫ x, x ^ 4 ∂(transferLaw hH h0 htr t ht : Measure ℝ) ≤
          C4 * t ^ ((4 : ℝ) / 3) * Real.exp (C4 * Phi (Real.log t)) := by
  have hd := two_le_of_traceless h0 htr
  obtain ⟨c₀, Cb, tb, hc₀, hb⟩ := Kpz.Main.bond hd
  obtain ⟨C, hC, h4⟩ := transferLaw_fourth_sharp hH h0 htr
  have hχ := chi_pos hH h0
  refine ⟨min (chi q * c₀) 1, max Cb 0, max C 1, max tb (Real.exp 1), lt_min (mul_pos hχ hc₀) one_pos,
    min_le_right _ _, le_max_right _ _, le_max_right _ _, le_max_right _ _, fun t ht htt => ?_⟩
  have hte : Real.exp 1 ≤ t := (le_max_right _ _).trans htt
  have htb : tb ≤ t := (le_max_left _ _).trans htt
  have ht0 : 0 < t := (Real.exp_pos 1).trans_le hte
  obtain ⟨hi2, hm2⟩ := transferLaw_second hH h0 htr t ht
  obtain ⟨hi4, hm4⟩ := h4 t ht hte
  obtain ⟨hl, -⟩ := hb q hH h0 htr t htb
  have hΦ : 0 ≤ Phi (Real.log t) := Phi_nonneg _
  have ht23 : 0 ≤ t ^ ((2 : ℝ) / 3) := by positivity
  have ht43 : 0 ≤ t ^ ((4 : ℝ) / 3) := by positivity
  refine ⟨hi2, hi4, hm2, ?_, ?_⟩
  · rw [hm2]
    have h1 : Real.exp (-(max Cb 0) * Phi (Real.log t)) ≤ Real.exp (-Cb * Phi (Real.log t)) :=
      Real.exp_le_exp.mpr (by nlinarith [le_max_left Cb 0])
    calc min (chi q * c₀) 1 * t ^ ((2 : ℝ) / 3) * Real.exp (-(max Cb 0) * Phi (Real.log t))
        ≤ chi q * c₀ * t ^ ((2 : ℝ) / 3) * Real.exp (-Cb * Phi (Real.log t)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (min_le_left _ _) ht23) h1 (Real.exp_pos _).le
            (mul_nonneg (mul_pos hχ hc₀).le ht23)
      _ = chi q * (c₀ * t ^ ((2 : ℝ) / 3) * Real.exp (-Cb * Phi (Real.log t))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl hχ.le
  · refine hm4.trans ?_
    have h1 : Real.exp (C * Phi (Real.log t)) ≤ Real.exp (max C 1 * Phi (Real.log t)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hΦ)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) ht43) h1 (Real.exp_pos _).le
      (mul_nonneg (hC.le.trans (le_max_left _ _)) ht43)

/-- **thm:transfer-moments** for the permutation chain and a nonzero traceless
Hermitian `q`.  There are `C, c > 0` and `t₀` (depending on `d` and `q`) such that for all
`t ≥ t₀`, with `J = J(t)` the transfer on the infinite chain and `Φ = Φ(log t)`:

* (i) `c t^{2/3} e^{-CΦ} ≤ E J² = χ X₁(t)` and `E J⁴ ≤ C t^{4/3} e^{CΦ}`;
* (ii) `c t^{p/3} e^{-CΦ} ≤ E|J|^p ≤ C t^{p/3} e^{CΦ}` for every `0 < p ≤ 4`;

and for every `0 < δ < 1/3` there is `t₁` with

* (iii) `P(t^{1/3-δ} < |J| < t^{1/3+δ}) ≥ c e^{-CΦ}` for all `t ≥ t₁`.

The limits stated in (ii) and (iii) are `transfer_moment_exponent`,
`transfer_window_carries_variance` and `transfer_window_prob_superpolynomial`.  In (iii) the time
`t₁` depends on `δ` (in the manuscript's wording `t₀` does not; that cannot hold, since at fixed
`t` the window shrinks to `|J| = t^{1/3}` as `δ → 0`); `C` and `c` do not depend on `δ`. -/
theorem transfer_moments (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) :
    ∃ C c t₀ : ℝ, 0 < C ∧ 0 < c ∧
      (∀ (t : ℝ) (ht : 0 ≤ t), t₀ ≤ t →
        (c * t ^ ((2 : ℝ) / 3) * Real.exp (-C * Phi (Real.log t)) ≤
            ∫ x, x ^ 2 ∂(transferLaw hH h0 htr t ht : Measure ℝ) ∧
          ∫ x, x ^ 2 ∂(transferLaw hH h0 htr t ht : Measure ℝ) =
            chi q * ∑' x : ℤ, |(x : ℝ)| * ct q t x ∧
          ∫ x, x ^ 4 ∂(transferLaw hH h0 htr t ht : Measure ℝ) ≤
            C * t ^ ((4 : ℝ) / 3) * Real.exp (C * Phi (Real.log t))) ∧
        (∀ p : ℝ, 0 < p → p ≤ 4 →
          c * t ^ (p / 3) * Real.exp (-C * Phi (Real.log t)) ≤
            ∫ x, |x| ^ p ∂(transferLaw hH h0 htr t ht : Measure ℝ) ∧
          ∫ x, |x| ^ p ∂(transferLaw hH h0 htr t ht : Measure ℝ) ≤
            C * t ^ (p / 3) * Real.exp (C * Phi (Real.log t)))) ∧
      (∀ δ : ℝ, 0 < δ → δ < 1 / 3 → ∃ t₁ : ℝ, ∀ (t : ℝ) (ht : 0 ≤ t), t₁ ≤ t →
        c * Real.exp (-C * Phi (Real.log t)) ≤
          (transferLaw hH h0 htr t ht : Measure ℝ).real (transferWindow δ t)) := by
  obtain ⟨c2, C2, C4, t₀, hc2, hc21, hC2, hC4, ht₀, hcore⟩ := transfer_core hH h0 htr
  have hC40 : 0 < C4 := by linarith
  have key : ∀ (t : ℝ) (ht : 0 ≤ t), t₀ ≤ t → ∀ p : ℝ, 0 < p → p ≤ 4 →
      c2 ^ 2 / (4 * C4) * t ^ (p / 3) * Real.exp (-(2 * C2 + C4) * Phi (Real.log t)) ≤
        ∫ x, |x| ^ p ∂(transferLaw hH h0 htr t ht : Measure ℝ) ∧
      ∫ x, |x| ^ p ∂(transferLaw hH h0 htr t ht : Measure ℝ) ≤
        (2 * C2 + C4) * t ^ (p / 3) * Real.exp ((2 * C2 + C4) * Phi (Real.log t)) := by
    intro t ht htt p hp0 hp4
    obtain ⟨hi2, hi4, -, h2, h4⟩ := hcore t ht htt
    obtain ⟨-, hup, hlow1, hlow2⟩ :=
      abs_moment_inequalities (transferLaw hH h0 htr t ht : Measure ℝ) hi4 hp0 hp4
    have ht1 : 1 ≤ t := (Real.one_le_exp zero_le_one).trans (ht₀.trans htt)
    exact moments_sandwich hc2 hc21 hC2 hC4 ht1 (Phi_nonneg _) hp0 hp4 h2 h4
      (integral_nonneg fun x => by positivity)
      (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg x) p) hup hlow1 hlow2
  refine ⟨2 * C2 + C4, c2 ^ 2 / (4 * C4), t₀, by linarith, by positivity, fun t ht htt => ?_,
    fun δ hδ0 _ => ?_⟩
  · obtain ⟨-, -, hm2, -, -⟩ := hcore t ht htt
    obtain ⟨hl2, -⟩ := key t ht htt 2 (by norm_num) (by norm_num)
    obtain ⟨-, hu4⟩ := key t ht htt 4 (by norm_num) (by norm_num)
    simp only [abs_rpow_two] at hl2
    simp only [abs_rpow_four] at hu4
    exact ⟨⟨hl2, hm2, hu4⟩, key t ht htt⟩
  · obtain ⟨T, hT1, hT⟩ := exp_Phi_le_rpow (a := C4 + C2) (η := δ) (by linarith) hδ0
    refine ⟨max (max t₀ T) ((4 * C4 / c2) ^ (1 / δ)), fun t ht htt => ?_⟩
    have ht₀' : t₀ ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans htt)
    have hT' : T ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans htt)
    have ht1 : 1 ≤ t := hT1.trans hT'
    obtain ⟨hi2, hi4, -, h2, h4⟩ := hcore t ht ht₀'
    have hbig : 4 * C4 / c2 ≤ t ^ δ := by
      have hpos : 0 ≤ 4 * C4 / c2 := by positivity
      calc 4 * C4 / c2 = ((4 * C4 / c2) ^ (1 / δ)) ^ δ := by
            rw [← Real.rpow_mul hpos, show 1 / δ * δ = 1 by field_simp, Real.rpow_one]
        _ ≤ t ^ δ := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans htt) hδ0.le
    exact window_prob (transferLaw hH h0 htr t ht : Measure ℝ) hi2 hi4 hc2 hC4 ht1 (Phi_nonneg _)
      h2 h4 (hT t hT') hbig

/-- **thm:transfer-moments (ii), growth exponent**:
`lim_{t→∞} log E|J(t)|^p / log t = p/3` for every `0 < p ≤ 4`. -/
theorem transfer_moment_exponent (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) {p : ℝ}
    (hp0 : 0 < p) (hp4 : p ≤ 4) :
    Tendsto (fun t : ℝ≥0 => Real.log (∫ x, |x| ^ p ∂(transferLaw hH h0 htr t t.property :
      Measure ℝ)) / Real.log t) atTop (𝓝 (p / 3)) := by
  obtain ⟨C, c, t₀, -, hc, hmain, -⟩ := transfer_moments hH h0 htr
  set f : ℝ → ℝ := fun t => if ht : 0 ≤ t then
    ∫ x, |x| ^ p ∂(transferLaw hH h0 htr t ht : Measure ℝ) else 0 with hf
  have hl : Tendsto (fun t : ℝ => Real.log (f t) / Real.log t) atTop (𝓝 (p / 3)) := by
    apply log_power_limit (a := c) (b := C) (A := C) (B := C) hc
    filter_upwards [eventually_ge_atTop (max t₀ 0)] with t ht
    have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
    simp only [hf, dif_pos ht0]
    exact (hmain t ht0 ((le_max_left _ _).trans ht)).2 p hp0 hp4
  have hcoe : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  refine (hl.comp hcoe).congr fun t => ?_
  simp only [Function.comp_def, hf]
  rw [dif_pos (NNReal.coe_nonneg t)]

/-- **thm:transfer-moments (iii), the window carries the variance**: for every
`0 < δ < 1/3`, `E[J(t)²; W_t] / E J(t)² → 1` with `W_t = {t^{1/3-δ} < |J(t)| < t^{1/3+δ}}`. -/
theorem transfer_window_carries_variance (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) {δ : ℝ}
    (hδ0 : 0 < δ) :
    Tendsto (fun t : ℝ≥0 =>
      (∫ x in transferWindow δ t, x ^ 2 ∂(transferLaw hH h0 htr t t.property : Measure ℝ)) /
        ∫ x, x ^ 2 ∂(transferLaw hH h0 htr t t.property : Measure ℝ)) atTop (𝓝 1) := by
  obtain ⟨c2, C2, C4, t₀, hc2, hc21, hC2, hC4, ht₀, hcore⟩ := transfer_core hH h0 htr
  obtain ⟨T, hT1, hT⟩ := exp_Phi_le_rpow (a := C4 + C2) (η := δ) (by linarith) hδ0
  have hcoe : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hlow : Tendsto (fun t : ℝ≥0 => 1 - 2 * C4 / c2 * (t : ℝ) ^ (-δ)) atTop (𝓝 1) := by
    have h1 := ((tendsto_rpow_neg_atTop hδ0).comp hcoe).const_mul (2 * C4 / c2)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  have hev : ∀ᶠ t : ℝ≥0 in atTop, max t₀ T ≤ (t : ℝ) := hcoe.eventually_ge_atTop _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hev] with t ht
    have ht₀' : t₀ ≤ (t : ℝ) := (le_max_left _ _).trans ht
    have hT' : T ≤ (t : ℝ) := (le_max_right _ _).trans ht
    obtain ⟨hi2, hi4, -, h2, h4⟩ := hcore t t.property ht₀'
    obtain ⟨hr, -⟩ := window_ratio (transferLaw hH h0 htr t t.property : Measure ℝ) hi2 hi4 hc2 hC4
      (hT1.trans hT') (Phi_nonneg _) h2 h4 (hT t hT')
    have hm2 : 0 < ∫ x, x ^ 2 ∂(transferLaw hH h0 htr t t.property : Measure ℝ) :=
      lt_of_lt_of_le (by have : (0 : ℝ) < t := lt_of_lt_of_le one_pos (hT1.trans hT'); positivity) h2
    rw [le_div_iff₀ hm2]
    exact hr
  · filter_upwards [hev] with t ht
    have ht₀' : t₀ ≤ (t : ℝ) := (le_max_left _ _).trans ht
    have hT' : T ≤ (t : ℝ) := (le_max_right _ _).trans ht
    obtain ⟨hi2, hi4, -, h2, h4⟩ := hcore t t.property ht₀'
    obtain ⟨-, hr⟩ := window_ratio (transferLaw hH h0 htr t t.property : Measure ℝ) hi2 hi4 hc2 hC4
      (hT1.trans hT') (Phi_nonneg _) h2 h4 (hT t hT')
    have hm2 : 0 < ∫ x, x ^ 2 ∂(transferLaw hH h0 htr t t.property : Measure ℝ) :=
      lt_of_lt_of_le (by have : (0 : ℝ) < t := lt_of_lt_of_le one_pos (hT1.trans hT'); positivity) h2
    rw [div_le_one hm2]
    exact hr

/-- **thm:transfer-moments (iii), last claim**: for every `0 < δ < 1/3` and every
`β > 0`, `t^β P(W_t) → ∞`. -/
theorem transfer_window_prob_superpolynomial (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 3) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun t : ℝ≥0 => (t : ℝ) ^ β *
      (transferLaw hH h0 htr t t.property : Measure ℝ).real (transferWindow δ t)) atTop atTop := by
  obtain ⟨C, c, t₀, hC, hc, -, hwin⟩ := transfer_moments hH h0 htr
  obtain ⟨t₁, ht₁⟩ := hwin δ hδ0 hδ1
  obtain ⟨T, hT1, hT⟩ := exp_Phi_le_rpow (a := C) (η := β / 2) hC.le (by positivity)
  have hcoe : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hgrow : Tendsto (fun t : ℝ≥0 => c * (t : ℝ) ^ (β / 2)) atTop atTop :=
    ((tendsto_rpow_atTop (by positivity : 0 < β / 2)).comp hcoe).const_mul_atTop hc
  refine tendsto_atTop_mono' _ ?_ hgrow
  filter_upwards [hcoe.eventually_ge_atTop (max t₁ T)] with t ht
  have ht₁' : t₁ ≤ (t : ℝ) := (le_max_left _ _).trans ht
  have hT' : T ≤ (t : ℝ) := (le_max_right _ _).trans ht
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le one_pos (hT1.trans hT')
  have hP := ht₁ t t.property ht₁'
  have hE := hT t hT'
  have hinv : (t : ℝ) ^ (-(β / 2)) ≤ Real.exp (-C * Phi (Real.log t)) := by
    rw [Real.rpow_neg ht0.le, show -C * Phi (Real.log (t : ℝ)) = -(C * Phi (Real.log t)) by ring,
      Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hE
  have e : (t : ℝ) ^ (β / 2) = (t : ℝ) ^ β * (t : ℝ) ^ (-(β / 2)) := by
    rw [← Real.rpow_add ht0]; congr 1; ring
  have htβ : 0 ≤ (t : ℝ) ^ β := by positivity
  calc c * (t : ℝ) ^ (β / 2) = (t : ℝ) ^ β * (c * (t : ℝ) ^ (-(β / 2))) := by rw [e]; ring
    _ ≤ (t : ℝ) ^ β * (c * Real.exp (-C * Phi (Real.log t))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv hc.le) htβ
    _ ≤ _ := mul_le_mul_of_nonneg_left hP htβ

end Kpz.Experiment
