import Kpz.Fibre.SwapMeasures
import Kpz.Setting.CharFun
import Kpz.LaxChain.Interface

/-!
# The Ward identity and the continuity of `m_1` (lem:ward)

General part (no chain): if the characteristic function of a finite measure `μ` on `ℝ` is twice
differentiable with bounded second derivative `φ₂`, then `∫ ω² dμ < ∞` and the measure
`ω² dμ` has characteristic function `-φ₂` (`charFun_withDensity_sq`).

Chain part: `-∂_t² φ^{e,e}_k = φ^{Ke,Ke}_k = D_k² φ^{𝗑,𝗑}_k` (`phi_Kev`, from lem:charge-current
(i) in the form `K e = i(𝗑 - 𝖲^{-1}𝗑)`), hence

* `Sk_ward`: `ω² dS_k = D_k² dI_k` for every `k` (eq:ward; field `ward`);
* `Sk_m1_cont`: `k ↦ ∫ |ω| dS_k` is continuous (field `m1_cont`), from the weak continuity of
  `S_k` and the uniform second moment `∫ ω² dS_k = 2 D_k² ≤ 8`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Matrix Filter Topology MeasureTheory Kpz.Lax
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.Fibre

open Kpz.CurrentBound Kpz.Setting

/-! ### Second moments from the characteristic function -/

section General

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

lemma half_sq_le_two_sub_two_cos {x : ℝ} (hx : |x| ≤ 1) : x ^ 2 / 2 ≤ 2 - 2 * Real.cos x := by
  have h1 := (abs_le.1 (Real.cos_bound hx)).2
  have h3 : x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  have h2 : |x| ^ 4 ≤ x ^ 2 := by
    have : |x| ^ 4 = x ^ 2 * x ^ 2 := by rw [← sq_abs x]; ring
    rw [this]; nlinarith [sq_nonneg x]
  linarith [sq_nonneg x]

/-- The truncated second-moment integrand. -/
private def trq (n : ℕ) : ℝ → ℝ≥0∞ :=
  Set.indicator {ω : ℝ | |ω| ≤ (n : ℝ) + 1} (fun ω => ENNReal.ofReal (ω ^ 2))

/-- A twice differentiable characteristic function with second derivative bounded by `M`
gives a second moment `≤ 4M`. -/
theorem lintegral_sq_le_of_charFun_deriv {φ₁ φ₂ : ℝ → ℂ} {M : ℝ}
    (h1 : ∀ t, HasDerivAt (charFun μ) (φ₁ t) t) (h2 : ∀ t, HasDerivAt φ₁ (φ₂ t) t)
    (hM : ∀ t, ‖φ₂ t‖ ≤ M) :
    ∫⁻ ω, ENNReal.ofReal (ω ^ 2) ∂μ ≤ ENNReal.ofReal (4 * M) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hLip : ∀ x y : ℝ, ‖φ₁ y - φ₁ x‖ ≤ M * ‖y - x‖ := fun x y =>
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ)
      (fun x _ => (h2 x).hasDerivWithinAt) (fun x _ => hM x) convex_univ (Set.mem_univ _)
      (Set.mem_univ _)
  have hGd : ∀ h, HasDerivAt (fun h => charFun μ h + charFun μ (0 - h))
      (φ₁ h + -φ₁ (0 - h)) h := fun h =>
    (h1 h).add (HasDerivAt.comp_const_sub 0 h (h1 (0 - h)))
  have hGb : ∀ h x : ℝ, |x| ≤ |h| → ‖φ₁ x + -φ₁ (0 - x)‖ ≤ 2 * M * |h| := by
    intro h x hx
    have := hLip (0 - x) x
    rw [← sub_eq_add_neg]
    refine this.trans ?_
    rw [Real.norm_eq_abs]
    have e : |x - (0 - x)| = 2 * |x| := by
      rw [show x - (0 - x) = 2 * x by ring, abs_mul]; simp
    rw [e]; nlinarith
  have hG2 : ∀ h : ℝ, ‖(charFun μ h + charFun μ (0 - h)) - (charFun μ 0 + charFun μ (0 - 0))‖
      ≤ 2 * M * h ^ 2 := by
    intro h
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc (-|h|) |h|)
      (x := 0) (y := h) (f := fun h => charFun μ h + charFun μ (0 - h))
      (f' := fun x => φ₁ x + -φ₁ (0 - x)) (C := 2 * M * |h|)
      (fun x _ => (hGd x).hasDerivWithinAt) (fun x hx => hGb h x (abs_le.2 hx)) (convex_Icc _ _)
      ⟨by simp, abs_nonneg h⟩ ⟨neg_abs_le h, le_abs_self h⟩
    simpa only [sub_zero, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] using this
  have hint : ∀ h : ℝ, ∫ ω, (2 - 2 * Real.cos (ω * h)) ∂μ ≤ 2 * M * h ^ 2 := by
    intro h
    have e1 : ∫ ω, (2 - 2 * Real.cos (ω * h)) ∂μ
        = 2 * μ.real Set.univ - 2 * (charFun μ h).re := by
      rw [integral_sub (integrable_const _) ((integrable_cos h).const_mul 2), integral_const,
        integral_const_mul, integral_cos_eq_re_charFun, smul_eq_mul, mul_comm]
    have e2 : ((charFun μ 0 + charFun μ (0 - 0)) - (charFun μ h + charFun μ (0 - h))).re
        = 2 * μ.real Set.univ - 2 * (charFun μ h).re := by
      rw [sub_zero, zero_sub, charFun_zero, charFun_neg]
      simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.conj_re]
      ring
    rw [e1, ← e2]
    calc _ ≤ ‖(charFun μ 0 + charFun μ (0 - 0)) - (charFun μ h + charFun μ (0 - h))‖ :=
          Complex.re_le_norm _
      _ = ‖(charFun μ h + charFun μ (0 - h)) - (charFun μ 0 + charFun μ (0 - 0))‖ :=
          norm_sub_rev _ _
      _ ≤ _ := hG2 h
  have htr : ∀ n : ℕ, ∫⁻ ω, trq n ω ∂μ ≤ ENNReal.ofReal (4 * M) := by
    intro n
    have hR0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpt : ∀ ω : ℝ, trq n ω
        ≤ ENNReal.ofReal (2 * ((n : ℝ) + 1) ^ 2 * (2 - 2 * Real.cos (ω * ((n : ℝ) + 1)⁻¹))) := by
      intro ω
      unfold trq
      by_cases hω : |ω| ≤ (n : ℝ) + 1
      · rw [Set.indicator_of_mem (show ω ∈ {ω : ℝ | |ω| ≤ (n : ℝ) + 1} from hω)]
        apply ENNReal.ofReal_le_ofReal
        have hx : |ω * ((n : ℝ) + 1)⁻¹| ≤ 1 := by
          rw [abs_mul, abs_inv, abs_of_pos hR0, ← div_eq_mul_inv, div_le_one hR0]; exact hω
        have := half_sq_le_two_sub_two_cos hx
        have e : ω ^ 2 = 2 * ((n : ℝ) + 1) ^ 2 * ((ω * ((n : ℝ) + 1)⁻¹) ^ 2 / 2) := by
          field_simp
        rw [e]; exact mul_le_mul_of_nonneg_left this (by positivity)
      · rw [Set.indicator_of_notMem (show ω ∉ {ω : ℝ | |ω| ≤ (n : ℝ) + 1} from hω)]
        exact zero_le
    have hnn : ∀ ω : ℝ, 0 ≤ 2 * ((n : ℝ) + 1) ^ 2 * (2 - 2 * Real.cos (ω * ((n : ℝ) + 1)⁻¹)) :=
      fun ω => mul_nonneg (by positivity) (by linarith [Real.cos_le_one (ω * ((n : ℝ) + 1)⁻¹)])
    calc ∫⁻ ω, trq n ω ∂μ
        ≤ ∫⁻ ω, ENNReal.ofReal
            (2 * ((n : ℝ) + 1) ^ 2 * (2 - 2 * Real.cos (ω * ((n : ℝ) + 1)⁻¹))) ∂μ :=
          lintegral_mono hpt
      _ = ENNReal.ofReal
            (∫ ω, 2 * ((n : ℝ) + 1) ^ 2 * (2 - 2 * Real.cos (ω * ((n : ℝ) + 1)⁻¹)) ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal
            (((integrable_const _).sub ((integrable_cos _).const_mul 2)).const_mul _)
            (Eventually.of_forall hnn)).symm
      _ ≤ ENNReal.ofReal (4 * M) := by
          apply ENNReal.ofReal_le_ofReal
          rw [integral_const_mul]
          have := hint ((n : ℝ) + 1)⁻¹
          calc 2 * ((n : ℝ) + 1) ^ 2 * ∫ ω, (2 - 2 * Real.cos (ω * ((n : ℝ) + 1)⁻¹)) ∂μ
              ≤ 2 * ((n : ℝ) + 1) ^ 2 * (2 * M * ((n : ℝ) + 1)⁻¹ ^ 2) :=
                mul_le_mul_of_nonneg_left this (by positivity)
            _ = 4 * M := by field_simp; ring
  have hmeas : ∀ n : ℕ, Measurable (trq n) := fun n =>
    Measurable.indicator (by fun_prop) (isClosed_le continuous_abs continuous_const).measurableSet
  have hlim : ∀ ω : ℝ, liminf (fun n : ℕ => trq n ω) atTop = ENNReal.ofReal (ω ^ 2) := by
    intro ω
    apply Tendsto.liminf_eq
    obtain ⟨N, hN⟩ := exists_nat_ge |ω|
    refine tendsto_atTop_of_eventually_const (i₀ := N) (fun n hn => ?_)
    unfold trq
    rw [Set.indicator_of_mem]
    show |ω| ≤ (n : ℝ) + 1
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  calc ∫⁻ ω, ENNReal.ofReal (ω ^ 2) ∂μ
      = ∫⁻ ω, liminf (fun n : ℕ => trq n ω) atTop ∂μ := by simp_rw [hlim]
    _ ≤ liminf (fun n => ∫⁻ ω, trq n ω ∂μ) atTop := lintegral_liminf_le hmeas
    _ ≤ ENNReal.ofReal (4 * M) := liminf_le_of_frequently_le' (Frequently.of_forall htr)

lemma integrable_sq_of_lintegral (h : ∫⁻ ω, ENNReal.ofReal (ω ^ 2) ∂μ ≠ ∞) :
    Integrable (fun ω : ℝ => ω ^ 2) μ :=
  ⟨Continuous.aestronglyMeasurable (by fun_prop),
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => sq_nonneg ω)).2
      (lt_top_iff_ne_top.2 h)⟩

lemma integrable_abs_of_lintegral (h : ∫⁻ ω, ENNReal.ofReal (ω ^ 2) ∂μ ≠ ∞) :
    Integrable (fun ω : ℝ => |ω|) μ := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add (integrable_sq_of_lintegral h))
    (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_abs]
  show |ω| ≤ 1 + ω ^ 2
  nlinarith [sq_nonneg (|ω| - 1), sq_abs ω]

/-- Differentiation under the integral sign for `t ↦ ∫ a(ω) e^{itω} dμ`. -/
lemma hasDerivAt_integral_cexp {a : ℝ → ℂ} (ha : Continuous a)
    (hi : Integrable (fun ω => ‖a ω‖) μ) (hi' : Integrable (fun ω => ‖a ω‖ * |ω|) μ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ ω, a ω * Complex.exp (t * ω * Complex.I) ∂μ)
      (∫ ω, a ω * (ω * Complex.I) * Complex.exp (t * ω * Complex.I) ∂μ) t := by
  have hd : ∀ (ω : ℝ) (s : ℝ), HasDerivAt (fun s : ℝ => a ω * Complex.exp (s * ω * Complex.I))
      (a ω * (ω * Complex.I) * Complex.exp (s * ω * Complex.I)) s := by
    intro ω s
    have h0 : HasDerivAt (fun s : ℝ => (s : ℂ) * ((ω : ℂ) * Complex.I)) ((ω : ℂ) * Complex.I) s := by
      have := ((hasDerivAt_id s).ofReal_comp).mul_const ((ω : ℂ) * Complex.I)
      simpa using this
    have h1 := (h0.cexp).const_mul (a ω)
    convert h1 using 1
    · funext s; rw [mul_assoc]
    · rw [mul_assoc (s : ℂ) (ω : ℂ) Complex.I]; ring
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (𝕜 := ℝ) (s := Set.univ)
    (F := fun (s : ℝ) (ω : ℝ) => a ω * Complex.exp (s * ω * Complex.I))
    (F' := fun (s : ℝ) (ω : ℝ) => a ω * (ω * Complex.I) * Complex.exp (s * ω * Complex.I))
    (bound := fun ω => ‖a ω‖ * |ω|) (x₀ := t) Filter.univ_mem
    (Eventually.of_forall fun s => Continuous.aestronglyMeasurable (by fun_prop))
    (Integrable.mono' hi (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun ω => by rw [norm_mul, Complex.norm_exp]; simp))
    (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun ω s _ => by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs]
      simp)
    hi' (Eventually.of_forall fun ω s _ => hd ω s)
  exact this.2

/-- If `charFun μ` is twice differentiable with bounded second derivative `φ₂`, then the
second moment of `μ` is finite and `ω² dμ` has characteristic function `-φ₂`. -/
theorem charFun_withDensity_sq {φ₁ φ₂ : ℝ → ℂ} {M : ℝ}
    (h1 : ∀ t, HasDerivAt (charFun μ) (φ₁ t) t) (h2 : ∀ t, HasDerivAt φ₁ (φ₂ t) t)
    (hM : ∀ t, ‖φ₂ t‖ ≤ M) :
    ∫⁻ ω, ENNReal.ofReal (ω ^ 2) ∂μ ≠ ∞ ∧
      ∀ t, charFun (μ.withDensity fun ω => ENNReal.ofReal (ω ^ 2)) t = -φ₂ t := by
  have hfin : ∫⁻ ω, ENNReal.ofReal (ω ^ 2) ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_sq_le_of_charFun_deriv h1 h2 hM)
  refine ⟨hfin, fun t => ?_⟩
  have hsq := integrable_sq_of_lintegral hfin
  have habs := integrable_abs_of_lintegral hfin
  have hc : charFun μ = fun t : ℝ => ∫ ω, (1 : ℂ) * Complex.exp (t * ω * Complex.I) ∂μ := by
    funext t; rw [charFun_apply_real]; simp
  have d1 : ∀ t : ℝ, HasDerivAt (charFun μ)
      (∫ ω, (1 : ℂ) * (ω * Complex.I) * Complex.exp (t * ω * Complex.I) ∂μ) t := by
    intro t
    have := hasDerivAt_integral_cexp (μ := μ) (a := fun _ => (1 : ℂ)) continuous_const
      (by simp) (by simpa using habs) t
    rw [hc]; exact this
  have hφ₁ : φ₁ = fun t : ℝ => ∫ ω, ((ω : ℂ) * Complex.I) * Complex.exp (t * ω * Complex.I) ∂μ := by
    funext t; rw [(h1 t).unique (d1 t)]; simp
  have e1 : (fun ω : ℝ => ‖(ω : ℂ) * Complex.I‖) = fun ω : ℝ => |ω| := by
    funext ω; rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have e2 : (fun ω : ℝ => ‖(ω : ℂ) * Complex.I‖ * |ω|) = fun ω : ℝ => ω ^ 2 := by
    funext ω
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, ← sq, sq_abs]
  have d2 : HasDerivAt φ₁
      (∫ ω, ((ω : ℂ) * Complex.I) * (ω * Complex.I) * Complex.exp (t * ω * Complex.I) ∂μ) t := by
    have := hasDerivAt_integral_cexp (μ := μ) (a := fun ω : ℝ => (ω : ℂ) * Complex.I)
      (by fun_prop)
      (by show Integrable (fun ω : ℝ => ‖(ω : ℂ) * Complex.I‖) μ; rw [e1]; exact habs)
      (by show Integrable (fun ω : ℝ => ‖(ω : ℂ) * Complex.I‖ * |ω|) μ; rw [e2]; exact hsq) t
    rw [hφ₁]; exact this
  rw [(h2 t).unique d2, charFun_apply_real,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun ω => ENNReal.ofReal_lt_top), ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  show (ENNReal.ofReal (ω ^ 2)).toReal • Complex.exp (t * ω * Complex.I)
    = -(((ω : ℂ) * Complex.I) * (ω * Complex.I) * Complex.exp (t * ω * Complex.I))
  rw [ENNReal.toReal_ofReal (sq_nonneg ω), Complex.real_smul]
  push_cast
  linear_combination ((ω : ℂ) ^ 2 * Complex.exp (t * ω * Complex.I)) * Complex.I_sq

end General

/-! ### The chain -/

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

lemma Dk_sq (k : ℝ) : Dk k ^ 2 = 2 - 2 * Real.cos k := by
  unfold Dk
  rw [mul_pow, sq_abs, Real.sin_sq_eq_half_sub, show 2 * (k / 2) = k by ring]; ring

lemma Dk_sq_le (k : ℝ) : Dk k ^ 2 ≤ 4 := by
  rw [Dk_sq]; linarith [Real.neg_one_le_cos k]

lemma ph_factor (k : ℝ) :
    1 - conj (Setting.ph k (-1)) - Setting.ph k (-1) + Setting.ph k (-1) * conj (Setting.ph k (-1)) = ((Dk k ^ 2 : ℝ) : ℂ) := by
  have hre : (Setting.ph k (-1)).re = Real.cos k := by
    rw [ph_re]; push_cast; rw [mul_neg, mul_one, Real.cos_neg]
  rw [mul_comm (Setting.ph k (-1)), ph_conj_mul, Dk_sq]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.conj_re,
      Complex.ofReal_re, hre]
    ring
  · simp only [Complex.add_im, Complex.sub_im, Complex.one_im, Complex.conj_im,
      Complex.ofReal_im]
    ring

end Kpz.Fibre
