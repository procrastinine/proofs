import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Laws on the line, their characteristic functions and their moments

* `tight_of_second`: laws with bounded second moments are tight;
* `exists_limit_of_charFun`: if moreover the characteristic functions converge pointwise, the laws converge weakly;
* `abs_moment_sub_le`: two laws on `[-R, R]` with uniformly close characteristic functions have close moments;
* `integrable_pow_of_limit`: a bound on an even moment passes to the weak limit.

For the third statement, `x^{2k}` is compared with the finite difference `((2 - 2cos θx)/θ²)^k`, whose integral is
a combination of `4^k` values of the characteristic function.
-/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ENNReal

namespace Kpz.TraceState

/-- Uniform second moments imply tightness on the real axis. -/
theorem tight_of_second {μ : ℕ → ProbabilityMeasure ℝ}
    (hi : ∀ n, Integrable (fun j : ℝ => j^2) (μ n : Measure ℝ))
    (hb : BddAbove (range (fun n => ∫ j : ℝ, j^2 ∂(μ n : Measure ℝ)))) :
    IsTightMeasureSet (range fun n => (μ n : Measure ℝ)) := by
  obtain ⟨M,hM⟩ := hb
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  by_cases he : ε = ⊤
  · exact ⟨∅,isCompact_empty,fun _ _ => he ▸ le_top⟩
  have hp := ENNReal.toReal_pos hε.ne' he
  let R := max 1 (M/ε.toReal)
  have hR : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hfac : M ≤ ε.toReal * R := by
    rw [mul_comm]; exact (div_le_iff₀ hp).1 (le_max_right _ _)
  refine ⟨Icc (-R) R,isCompact_Icc,?_⟩
  rintro _ ⟨n,rfl⟩
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun j : ℝ => sq_nonneg j) (hi n) R
  have hs : (Icc (-R) R)ᶜ ⊆ {j : ℝ | R ≤ j^2} := by
    intro j hj
    have h : R < |j| := by
      by_contra! h
      exact hj (abs_le.mp h)
    have hh := le_self_pow₀ (hR.trans h.le) (by decide : 2 ≠ 0)
    change R ≤ j^2
    simpa only [sq_abs] using h.le.trans hh
  have hm' := (measureReal_mono (μ := (μ n : Measure ℝ)) hs).trans ((le_div_iff₀ hR0).2 (by
    have := hm.trans (hM (mem_range_self n)); nlinarith : _ ≤ M))
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) he).mp
  exact hm'.trans ((div_le_iff₀ hR0).2 hfac)

/-- Laws with bounded second moments and pointwise convergent characteristic functions converge weakly. -/
theorem exists_limit_of_charFun {μ : ℕ → ProbabilityMeasure ℝ}
    (hi : ∀ n, Integrable (fun j : ℝ => j^2) (μ n : Measure ℝ))
    (hb : BddAbove (range (fun n => ∫ j : ℝ, j^2 ∂(μ n : Measure ℝ))))
    (hφ : ∀ u, ∃ z, Tendsto (fun n => charFun (μ n : Measure ℝ) u) atTop (𝓝 z)) :
    ∃ ν : ProbabilityMeasure ℝ, Tendsto μ atTop (𝓝 ν) := by
  have hcompact : IsCompact (closure (range μ)) := by
    apply isCompact_closure_of_isTightMeasureSet
    have eq : {((ν : ProbabilityMeasure ℝ) : Measure ℝ) | ν ∈ range μ} = range (fun n => (μ n : Measure ℝ)) := by
      ext z; constructor
      · rintro ⟨a,⟨n,rfl⟩,rfl⟩; exact ⟨n,rfl⟩
      · rintro ⟨n,rfl⟩; exact ⟨_,⟨n,rfl⟩,rfl⟩
    rw [eq]
    exact tight_of_second hi hb
  obtain ⟨ν,_,j,hj,hν⟩ := hcompact.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  refine ⟨ν,ProbabilityMeasure.tendsto_of_tendsto_charFun (fun u => ?_)⟩
  obtain ⟨z,hz⟩ := hφ u
  have hsub := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hν u
  have eq := tendsto_nhds_unique (hz.comp hj.tendsto_atTop) hsub
  simpa only [eq] using hz

/-- The integrals of the finite differences of the exponentials. -/
theorem norm_integral_cos_pow_sub_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ε : ℝ}
    (h : ∀ u, ‖charFun μ u - charFun ν u‖ ≤ ε) (θ : ℝ) (k : ℕ) : ∀ a : ℝ,
    ‖∫ x, ((2 - 2 * Real.cos (θ * x) : ℝ) : ℂ) ^ k * Complex.exp (a * x * Complex.I) ∂μ -
      ∫ x, ((2 - 2 * Real.cos (θ * x) : ℝ) : ℂ) ^ k * Complex.exp (a * x * Complex.I) ∂ν‖ ≤ 4 ^ k * ε := by
  induction k with
  | zero =>
    intro a
    simp only [pow_zero, one_mul]
    rw [← charFun_apply_real, ← charFun_apply_real]; exact h a
  | succ k ih =>
    intro a
    obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ → ℂ, g = fun (a x : ℝ) =>
      ((2 - 2 * Real.cos (θ * x) : ℝ) : ℂ) ^ k * Complex.exp (a * x * Complex.I) := ⟨_, rfl⟩
    have hint : ∀ (a : ℝ) (m : Measure ℝ) [IsProbabilityMeasure m], Integrable (g a) m := by
      intro a m _
      refine Integrable.of_bound (C := 4 ^ k) (by rw [hg]; fun_prop) (ae_of_all _ fun x => ?_)
      rw [hg]
      simp only
      rw [norm_mul, norm_pow, Complex.norm_real, show (a : ℂ) * x * Complex.I = ((a * x : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ k
      rw [abs_le]; constructor <;> linarith [Real.cos_le_one (θ * x), Real.neg_one_le_cos (θ * x)]
    have e : ∀ x : ℝ, ((2 - 2 * Real.cos (θ * x) : ℝ) : ℂ) ^ (k + 1) * Complex.exp (a * x * Complex.I) =
        2 * g a x - g (a + θ) x - g (a - θ) x := fun x => by
      have h1 : Complex.exp (((a + θ : ℝ) : ℂ) * x * Complex.I) =
          Complex.exp (a * x * Complex.I) * Complex.exp ((θ * x : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have h2 : Complex.exp (((a - θ : ℝ) : ℂ) * x * Complex.I) =
          Complex.exp (a * x * Complex.I) * Complex.exp (-(θ * x : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have h3 : ((Real.cos (θ * x) : ℝ) : ℂ) * 2 =
          Complex.exp ((θ * x : ℂ) * Complex.I) + Complex.exp (-(θ * x : ℂ) * Complex.I) := by
        rw [Complex.ofReal_cos, Complex.cos]; push_cast; ring
      rw [hg]
      simp only
      rw [h1, h2, pow_succ]
      push_cast at h3 ⊢
      linear_combination (-((2 - 2 * Complex.cos (θ * x)) ^ k * Complex.exp (a * x * Complex.I))) * h3
    have hs : ∀ (m : Measure ℝ) [IsProbabilityMeasure m],
        ∫ x, ((2 - 2 * Real.cos (θ * x) : ℝ) : ℂ) ^ (k + 1) * Complex.exp (a * x * Complex.I) ∂m =
          2 * (∫ x, g a x ∂m) - (∫ x, g (a + θ) x ∂m) - ∫ x, g (a - θ) x ∂m := by
      intro m _
      simp only [e]
      have i1 : Integrable (fun x => 2 * g a x) m := (hint a m).const_mul 2
      have i2 : Integrable (fun x => 2 * g a x - g (a + θ) x) m := i1.sub (hint _ m)
      rw [integral_sub i2 (hint _ m), integral_sub i1 (hint _ m), integral_const_mul]
    have b1 := ih a
    have b2 := ih (a + θ)
    have b3 := ih (a - θ)
    rw [hs μ, hs ν]
    have hg' : ∀ (b : ℝ) (m : Measure ℝ), ∫ x, ((2 - 2 * Real.cos (θ * x) : ℝ) : ℂ) ^ k *
        Complex.exp (b * x * Complex.I) ∂m = ∫ x, g b x ∂m := fun b m => by rw [hg]
    rw [hg', hg'] at b1 b2 b3
    rw [show 2 * (∫ x, g a x ∂μ) - (∫ x, g (a + θ) x ∂μ) - (∫ x, g (a - θ) x ∂μ) -
      (2 * (∫ x, g a x ∂ν) - (∫ x, g (a + θ) x ∂ν) - ∫ x, g (a - θ) x ∂ν) =
      2 * ((∫ x, g a x ∂μ) - ∫ x, g a x ∂ν) - ((∫ x, g (a + θ) x ∂μ) - ∫ x, g (a + θ) x ∂ν) -
        ((∫ x, g (a - θ) x ∂μ) - ∫ x, g (a - θ) x ∂ν) by ring]
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
    rw [norm_mul, Complex.norm_ofNat, pow_succ]
    linarith

/-- The finite difference `((2 - 2cos θx)/θ²)^k` is close to `x^{2k}` on `[-R, R]`. -/
theorem abs_finite_diff_sub_le {R θ x : ℝ} (hθ : 0 < θ) (hθR : θ * R ≤ 1) (hx : |x| ≤ R) (k : ℕ) :
    |(2 - 2 * Real.cos (θ * x)) ^ k / θ ^ (2 * k) - x ^ (2 * k)| ≤ k * θ ^ 2 * R ^ (2 * k + 2) := by
  have hR0 : 0 ≤ R := (abs_nonneg x).trans hx
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  obtain ⟨A, hA⟩ : ∃ A, A = (2 - 2 * Real.cos (θ * x)) / θ ^ 2 := ⟨_, rfl⟩
  have hθ2 : 0 < θ ^ 2 := by positivity
  have hy : |θ * x| ≤ 1 := by
    rw [abs_mul, abs_of_pos hθ]; exact (mul_le_mul_of_nonneg_left hx hθ.le).trans hθR
  have hx2 : x ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hA0 : 0 ≤ A := by rw [hA]; exact div_nonneg (by linarith [Real.cos_le_one (θ * x)]) hθ2.le
  have hA1 : A ≤ x ^ 2 := by
    rw [hA, div_le_iff₀ hθ2]
    have := Real.one_sub_sq_div_two_le_cos (x := θ * x)
    nlinarith
  have hA2 : x ^ 2 - A ≤ θ ^ 2 * R ^ 4 := by
    have h1 := (abs_le.1 (Real.cos_bound hy)).2
    have h2 : |θ * x| ^ 4 = θ ^ 4 * (x ^ 2) ^ 2 := by
      rw [show |θ * x| ^ 4 = (|θ * x| ^ 2) ^ 2 by ring, sq_abs]; ring
    have h3 : (x ^ 2) ^ 2 ≤ R ^ 4 := by
      have := pow_le_pow_left₀ (sq_nonneg x) hx2 2
      calc _ ≤ (R ^ 2) ^ 2 := this
        _ = _ := by ring
    have h4 : A * θ ^ 2 = 2 - 2 * Real.cos (θ * x) := by rw [hA]; field_simp
    have h5 : (x ^ 2 - A) * θ ^ 2 ≤ θ ^ 2 * R ^ 4 * θ ^ 2 := by
      have h6 : θ ^ 4 * (x ^ 2) ^ 2 ≤ θ ^ 4 * R ^ 4 := mul_le_mul_of_nonneg_left h3 (by positivity)
      have h7 : 0 ≤ θ ^ 4 * (x ^ 2) ^ 2 := by positivity
      nlinarith
    exact le_of_mul_le_mul_right h5 hθ2
  have e1 : (2 - 2 * Real.cos (θ * x)) ^ k / θ ^ (2 * k) = A ^ k := by rw [hA, div_pow, ← pow_mul]
  rw [e1, pow_mul]
  refine (abs_pow_sub_pow_le A (x ^ 2) k).trans ?_
  have hm : max |A| |x ^ 2| ≤ R ^ 2 := by
    rw [abs_of_nonneg hA0, abs_of_nonneg (sq_nonneg x)]; exact max_le (hA1.trans hx2) hx2
  have h8 : max |A| |x ^ 2| ^ (k - 1) ≤ (R ^ 2) ^ (k - 1) :=
    pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) hm _
  have h9 : |A - x ^ 2| ≤ θ ^ 2 * R ^ 4 := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact hA2
  calc |A - x ^ 2| * k * max |A| |x ^ 2| ^ (k - 1) ≤ θ ^ 2 * R ^ 4 * k * (R ^ 2) ^ (k - 1) := by gcongr
    _ = k * θ ^ 2 * R ^ (2 * k + 2) := by
        rw [← pow_mul, show 2 * k + 2 = 4 + 2 * (k - 1) by omega, pow_add]; ring

/-- **Characteristic functions control moments on a bounded interval.** -/
theorem abs_moment_sub_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ε R θ : ℝ}
    (h : ∀ u, ‖charFun μ u - charFun ν u‖ ≤ ε) (hθ : 0 < θ) (hθR : θ * R ≤ 1) (hμ : ∀ᵐ x ∂μ, |x| ≤ R)
    (hν : ∀ᵐ x ∂ν, |x| ≤ R) (k : ℕ) :
    |∫ x, x ^ (2 * k) ∂μ - ∫ x, x ^ (2 * k) ∂ν| ≤ 4 ^ k * ε / θ ^ (2 * k) + 2 * (k * θ ^ 2 * R ^ (2 * k + 2)) := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun x => (2 - 2 * Real.cos (θ * x)) ^ k / θ ^ (2 * k) := ⟨_, rfl⟩
  have hint : ∀ (m : Measure ℝ) [IsProbabilityMeasure m], Integrable F m := by
    intro m _
    refine Integrable.of_bound (C := 4 ^ k / θ ^ (2 * k)) (by rw [hF]; fun_prop) (ae_of_all _ fun x => ?_)
    rw [hF]
    simp only
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (pow_pos hθ (2 * k))]
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ?_ k) (by positivity)
    rw [abs_le]; constructor <;> linarith [Real.cos_le_one (θ * x), Real.neg_one_le_cos (θ * x)]
  have hpow : ∀ (m : Measure ℝ) [IsProbabilityMeasure m], (∀ᵐ x ∂m, |x| ≤ R) →
      Integrable (fun x : ℝ => x ^ (2 * k)) m := by
    intro m _ hm
    refine Integrable.of_bound (C := R ^ (2 * k)) (by fun_prop) (hm.mono fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx _
  have h1 : ∀ (m : Measure ℝ) [IsProbabilityMeasure m], (∀ᵐ x ∂m, |x| ≤ R) →
      |∫ x, F x ∂m - ∫ x, x ^ (2 * k) ∂m| ≤ k * θ ^ 2 * R ^ (2 * k + 2) := by
    intro m _ hm
    rw [← integral_sub (hint m) (hpow m hm), ← Real.norm_eq_abs]
    have h4 := norm_integral_le_of_norm_le_const (μ := m) (f := fun x => F x - x ^ (2 * k))
      (C := k * θ ^ 2 * R ^ (2 * k + 2)) (hm.mono fun x hx => by
        rw [Real.norm_eq_abs, hF]; exact abs_finite_diff_sub_le hθ hθR hx k)
    rwa [probReal_univ, mul_one] at h4
  have h2 : |∫ x, F x ∂μ - ∫ x, F x ∂ν| ≤ 4 ^ k * ε / θ ^ (2 * k) := by
    have h3 := norm_integral_cos_pow_sub_le h θ k 0
    have e : ∀ m : Measure ℝ, ∫ x, ((2 - 2 * Real.cos (θ * x) : ℝ) : ℂ) ^ k *
        Complex.exp (((0 : ℝ) : ℂ) * x * Complex.I) ∂m = ((θ ^ (2 * k) * ∫ x, F x ∂m : ℝ) : ℂ) := fun m => by
      rw [← integral_const_mul, ← integral_complex_ofReal]
      congr 1; funext x
      have hθk : θ ^ (2 * k) ≠ 0 := by positivity
      rw [hF, Complex.ofReal_zero, zero_mul, zero_mul, Complex.exp_zero, mul_one]
      simp only
      rw [mul_div_cancel₀ _ hθk]; push_cast; ring
    rw [e, e, ← Complex.ofReal_sub, Complex.norm_real, ← mul_sub, norm_mul, Real.norm_of_nonneg (by positivity),
      Real.norm_eq_abs] at h3
    rw [le_div_iff₀ (by positivity)]; linarith
  have a1 := h1 μ hμ
  have a2 := h1 ν hν
  rw [abs_le] at a1 a2 h2 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, h2.1, h2.2]

/-- **A bound on an even moment passes to the weak limit.** -/
theorem integrable_pow_of_limit {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (hμ : Tendsto μ atTop (𝓝 ν)) {k : ℕ} {C : ℝ}
    (hC : ∀ᶠ n in atTop, Integrable (fun x : ℝ => x ^ (2 * k)) (μ n : Measure ℝ) ∧
      ∫ x, x ^ (2 * k) ∂(μ n : Measure ℝ) ≤ C) :
    Integrable (fun x : ℝ => x ^ (2 * k)) (ν : Measure ℝ) ∧ ∫ x, x ^ (2 * k) ∂(ν : Measure ℝ) ≤ C := by
  have hnn : 0 ≤ fun x : ℝ => x ^ (2 * k) := fun x => by
    simp only [Pi.zero_apply]; rw [pow_mul]; positivity
  have hcont : Continuous fun x : ℝ => x ^ (2 * k) := by fun_prop
  have hC0 : 0 ≤ C := by
    obtain ⟨n, hn⟩ := hC.exists
    exact (integral_nonneg hnn).trans hn.2
  have h1 := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ := (ν : Measure ℝ)) (μs := fun n => (μ n : Measure ℝ)) hcont hnn
    fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hG
  have h2 : ∫⁻ x, ENNReal.ofReal (x ^ (2 * k)) ∂(ν : Measure ℝ) ≤ ENNReal.ofReal C := by
    refine h1.trans (liminf_le_of_frequently_le' (Eventually.frequently ?_))
    filter_upwards [hC] with n hn
    rw [← ofReal_integral_eq_lintegral_ofReal hn.1 (ae_of_all _ hnn)]
    exact ENNReal.ofReal_le_ofReal hn.2
  have h3 : Integrable (fun x : ℝ => x ^ (2 * k)) (ν : Measure ℝ) := by
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)]
    exact h2.trans_lt ENNReal.ofReal_lt_top
  refine ⟨h3, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal h3 (ae_of_all _ hnn)] at h2
  exact (ENNReal.ofReal_le_ofReal_iff hC0).1 h2

end Kpz.TraceState
