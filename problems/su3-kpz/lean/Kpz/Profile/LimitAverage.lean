import Kpz.Profile.LimitMarks

/-!
# Averaging a separated-list estimate

Only the growth of the error with list length and inverse separation
matters for averaging. If the error is small on the separated lists,
the quadratic bound on all lists can be used on the complement. One
weighted square then gives a bound involving a single Poisson moment.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal
namespace Kpz.Profile

variable {X : Type*} [MeasurableSpace X]
variable {r : ℝ≥0} {ν : Measure X} [IsProbabilityMeasure ν] {v : X → ℝ}
variable {W : Set X} {N R D H C : ℝ} {p : ℕ}

lemma integrable_sample_cost {f : Sample X → ℝ} (hf : AEMeasurable f (sampleLaw r ν))
    (hb : ∀ᵐ s ∂sampleLaw r ν, |f s| ≤ C*(1+(s.1:ℝ))^2) :
    Integrable f (sampleLaw r ν) :=
  ((sample_moment (sample_length r ν) 2).1.const_mul C).mono'
    hf.aestronglyMeasurable (hb.mono fun _ h => by rw [Real.norm_eq_abs]; exact h)

private lemma sample_error_majorant {a u w : ℝ} (ha : 1 ≤ a) (hH : 0 < H) (hC : 0 < C)
    {Q : Prop} [Decidable Q] (hu : |u| ≤ C*a^2) (hw : |w| ≤ C*a^2)
    (hg : ¬Q → |u-w| ≤ C*a^p/H) :
    |u-w| ≤ C/H*a^(p+4) + C*H*(if Q then 1 else 0) := by
  by_cases hq : Q
  · rw [ite_eq_left hq,mul_one]
    refine (abs_sub u w).trans ((add_le_add hu hw).trans ?_)
    have he : a^4 ≤ a^(p+4) := pow_le_pow_right₀ ha (by omega)
    refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left he
      (by positivity : 0 ≤ C/H)) _)
    field_simp
    nlinarith only [sq_nonneg (a^2-H)]
  · rw [ite_eq_right hq,mul_zero,add_zero]
    apply (hg hq).trans
    rw [mul_div_right_comm]
    gcongr
    omega

/-- At inverse separation R, the good-list estimate needs accuracy
R^(-1/2). A loss of this order also controls all excluded lists. -/
theorem MarkBounds.average (h : MarkBounds r ν v W N R D)
    (hR : 0 < R) (hRN : R ≤ N) (hD : 1 ≤ D) (hH : 0 < H) (hh : H^2 = R)
    (hC : 0 < C) {f g : Sample X → ℝ} (hf : AEMeasurable f (sampleLaw r ν))
    (hg : AEMeasurable g (sampleLaw r ν))
    (hf' : ∀ᵐ s ∂sampleLaw r ν, |f s| ≤ C*(1+(s.1:ℝ))^2)
    (hg' : ∀ᵐ s ∂sampleLaw r ν, |g s| ≤ C*(1+(s.1:ℝ))^2)
    (hgood : ∀ᵐ s ∂sampleLaw r ν, s ∉ excludedMarks v W R →
      |f s - g s| ≤ C*(1+(s.1:ℝ))^p/H) :
    |(∫ s, f s ∂sampleLaw r ν) - (∫ s, g s ∂sampleLaw r ν)| ≤
      C/H * (momentConstant (p+4) + 3) * (1+D)^(p+4) := by
  classical
  have hd := zero_lt_one.trans_le hD
  have hi := integrable_sample_cost hf hf'
  have hj := integrable_sample_cost hg hg'
  rw [← integral_sub hi hj, ← Real.norm_eq_abs]
  obtain ⟨hm,hm'⟩ := sample_moment (sample_length r ν) (p+4)
  have hbad := (integrable_const (μ := sampleLaw r ν) (1:ℝ)).indicator h.measurable
  refine (norm_integral_le_of_norm_le
    ((hm.const_mul (C/H)).add (hbad.const_mul (C*H))) ?_).trans ?_
  · filter_upwards [hf',hg',hgood] with s h₁ h₂ h₃
    rw [Real.norm_eq_abs]
    exact sample_error_majorant (by simp) hH hC h₁ h₂ h₃
  · simp only [Pi.add_apply]
    rw [integral_add (hm.const_mul (C/H)) (hbad.const_mul (C*H)), integral_const_mul,
      integral_const_mul, integral_indicator_const _ h.measurable,smul_eq_mul,mul_one]
    have hx := h.excluded_le hR hRN hD
    refine (add_le_add (mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ C/H))
      (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ C*H))).trans ?_
    have hb : C*H*(3*D^2/R) = C/H*3*D^2 := by rw [← hh]; field_simp
    have hm₀ : 0 ≤ momentConstant (p+4) := by unfold momentConstant; positivity
    have hl : D^2 ≤ (1+D)^(p+4) :=
      (pow_le_pow_left₀ hd.le (by linarith : D ≤ 1+D) 2).trans
        (pow_le_pow_right₀ (by linarith : 1 ≤ 1+D) (by omega))
    rw [hb, mul_add (C/H), add_mul, ← mul_assoc (C/H)]
    have hr := h.count_le
    gcongr

/-- The scale R = N^δ can be chosen with a fixed exponent depending
only on the degree of the separation loss and the finite-list rate. -/
lemma separation_exponent {c : ℝ} (hc : 0 < c) (b : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
    ∀ᶠ N : ℝ in atTop, 1 ≤ N^δ ∧ N^δ ≤ N/2 ∧
      (N^δ)^b*N^(-c) ≤ (N^(δ/2))⁻¹ := by
  let δ := min (1/2) (c/(b+1))
  have hδ : 0 < δ := by unfold δ; positivity
  have h₁ : δ ≤ 1/2 := min_le_left _ _
  have h₂ : δ*(b+1) ≤ c := (le_div_iff₀ (by positivity : 0 < (b:ℝ)+1)).mp (min_le_right _ _)
  refine ⟨δ,hδ,h₁,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by linarith : 0 < 1-δ)).eventually_ge_atTop 2] with N hn hh
  have hN := zero_lt_one.trans_le hn
  refine ⟨one_le_rpow hn hδ.le, ?_, ?_⟩
  · rw [Real.rpow_sub hN,Real.rpow_one,le_div_iff₀ (by positivity)] at hh
    linarith
  · rw [← Real.rpow_mul_natCast hN.le, ← Real.rpow_add hN, ← Real.rpow_neg hN.le]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)

end Kpz.Profile
