module

public import Kpz.Profile.WaveSquareBoundary

/-!
# Applying the Gaussian variance inequality to the two boundary inputs

There are two derivatives for each input because the normalized trace
has two matrix arguments. Each derivative is a contour projection of
a product of four matrices. Their joint distribution is unrestricted.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Square.Variation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {L n : ℝ}

def scale (L n : ℝ) := (10^3 * (cap L)^3 * √(L * log L))/n

omit [IsProbabilityMeasure μ] in
private lemma square_integral (D : Lp H 2 μ) : ∫ ω, ‖D ω‖^2 ∂μ = ‖D‖^2 := by
  let _ := InnerProductSpace.rclikeToReal ℂ H
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

lemma scale_nonneg (hl : 1 < L) (hn : L^9 ≤ n) : 0 ≤ scale L n := by
  have hl' := zero_lt_one.trans hl
  have hb := cap_pos hl'
  have hp := (pow_pos hl' _).trans_le hn
  unfold scale
  positivity


open Schur

variable {m : ℕ} {a b : ℂ} {l : ℝ} {W : ℂ → Ω → Operator m} {K Z : Op H}

/-- A variation in a drift direction gives the cyclic trace pairing
with a conjugate of the relative product. The phase includes the contour
differential and the sign from differentiating an inverse. -/
def Integrand (μ : Measure Ω) (W : ℂ → Ω → Operator m) (L : ℝ) (a b : ℂ)
    (D : Lp (Coefficients m) 2 μ) : Prop :=
  ∃ (V : Ω → Operator m) (c : ℂ), Inserted μ L V ∧ ‖c‖ = 1 ∧
    ∀ᵐ ω ∂μ, D ω = c • coefficients ((V ω)⁻¹ * W (spectral 1 b) ω *
      (W (spectral 1 a) ω)⁻¹ * V ω)

variable (o : Observation μ W l K Z) (hL : 10^27 ≤ L) (hm : L^9 ≤ m)
  (hl : 0 ≤ l) (hl' : l ≤ L) (hk : ‖K‖ ≤ 2) (hu : ‖Z‖ ≤ 1)
  (ha : |a.im| ≤ thickness L) (hb : |b.im| ≤ thickness L)

include o hL hm hl hl' hk hu ha hb in
theorem Integrand.norm {D : Lp (Coefficients m) 2 μ} (h : Integrand μ W L a b D) :
    ‖D‖ ≤ scale L m := by
  obtain ⟨V,c,hv,hc,hd⟩ := h
  let X : Fin 4 → Ω → ℝ := ![extreme ∘ V,extreme ∘ W (spectral 1 a),
    extreme ∘ V,extreme ∘ W (spectral 1 b)]
  have hx (i : Fin 4) : High μ L (X i) := by
    fin_cases i
    · exact hv.high hL hm
    · exact o.moment hL hm hl hl' ha
    · exact hv.high hL hm
    · exact o.moment hL hm hl hl' hb
  have h₁ : 1 < L := lt_of_lt_of_le (by norm_num) hL
  have h₂ := zero_lt_one.trans h₁
  have hg := Real.log_pos h₁
  have hp := (pow_pos h₂ _).trans_le hm
  have hp' : 0 < m := by exact_mod_cast hp
  have hf : ∀ᵐ ω ∂μ, (m:ℝ)^2 * ‖D ω‖^2 ≤ product (fun i => X i ω) (lengthOn W b ω) := by
    filter_upwards [hd] with ω hω
    rw [hω,norm_smul,hc,one_mul,coefficients_size _ hp']
    exact direction_product _ _ _
  obtain ⟨hi,hs⟩ := o.second hL hm hl hl' hk hu hb
  have he := integrated hL hx (fun _ => direction_nonneg _) hi
    (fun _ => direction_bound _ hp') hs (fun _ => by positivity) hf
  rw [integral_const_mul,square_integral] at he
  apply (sq_le_sq₀ (norm_nonneg _) (scale_nonneg h₁ hm)).mp
  rw [scale,div_pow,le_div_iff₀ (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
  linarith only [he]

/-- One term of the Cauchy projection on a boundary. Index i chooses
the boundary, while j chooses the argument being differentiated. -/
def Projected (μ : Measure Ω) (W : ℂ → Ω → Operator m) (L : ℝ) (a b : ℂ)
    (i j : Fin 2) (D : Lp (Coefficients m) 2 μ) : Prop :=
  let u := boundary i (if j = 0 then a else b)
  ∃ (R : ℝ) (G : ℝ → Lp (Coefficients m) 2 μ), exp (1/(100*L)) ≤ R ∧
    (∀ t, |t| ≤ π → Integrand μ W L a b (G t)) ∧
    D = ((1+u)/(2*π:ℂ)) •
      (∫ t in Ioc (-π) π, (Complex.exp (Complex.I*t) - (‖u‖/R:ℝ))⁻¹ • G t)

include o hL hm hl hl' hk hu ha hb in
theorem Projected.norm {i j : Fin 2} {D : Lp (Coefficients m) 2 μ}
    (h : Projected μ W L a b i j D) : ‖D‖ ≤ 6*log L * scale L m := by
  obtain ⟨R,G,hr,hg,rfl⟩ := h
  have h₀ : 1 < L := lt_of_lt_of_le (by norm_num) hL
  have hr' := (exp_pos _).trans_le hr
  have hy : |(if j = 0 then a else b).im| ≤ thickness L := by split <;> assumption
  obtain ⟨hc,hs⟩ := boundary_bounds hL hy i hr
  exact Contour.projection hL (by positivity) hs hc (scale_nonneg h₀ hm)
    (fun t ht => (hg t ht).norm o hL hm hl hl' hk hu ha hb)

/-- The variance inequality is applied to two independent boundary
noises. Each derivative is the sum of two projected variations. -/
def Gaussian (μ : Measure Ω) (W : ℂ → Ω → Operator m) (l L : ℝ) (a b : ℂ)
    (z : Lp ℂ 2 μ) : Prop :=
  ∃ D : Fin 2 → Fin 2 → ℝ → Lp (Coefficients m) 2 μ,
    (∀ i j, ∀ y ∈ Ioo 0 l, Projected μ W L a b i j (D i j y)) ∧
    ‖z‖^2 ≤ ∑ i, ∫ y in Ioo 0 l, ‖D i 0 y + D i 1 y‖^2

private lemma price (hl : 1 < L) (hn : L^9 ≤ n) :
    2 * (L * (12*log L * scale L n)^2) ≤ scalarVariance L n := by
  have hl' := zero_lt_one.trans hl
  have hg := Real.log_pos hl
  have hp := (pow_pos hl' _).trans_le hn
  unfold scale scalarVariance
  rw [mul_pow,div_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),← pow_mul (cap L),
    Nat.mul_comm 3 2,pow_mul (cap L),cap_sq hl']
  field_simp
  norm_num

include o hL hm hl hl' hk hu ha hb in
theorem Gaussian.variance {z : Lp ℂ 2 μ} (h : Gaussian μ W l L a b z) :
    ‖z‖^2 ≤ scalarVariance L m := by
  obtain ⟨D,hd,he⟩ := h
  have h₀ : 1 < L := lt_of_lt_of_le (by norm_num) hL
  let C := 12*log L * scale L m
  have hf (i : Fin 2) : (∫ y in Ioo 0 l, ‖D i 0 y + D i 1 y‖^2) ≤ L*C^2 := by
    have hi : IntegrableOn (fun _ => C^2) (Ioo 0 l) := integrableOn_const measure_Ioo_lt_top.ne
    refine le_trans (integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun y => sq_nonneg _) hi ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      unfold C
      have hp j := (hd i j y hy).norm o hL hm hl hl' hk hu ha hb
      linarith only [norm_add_le (D i 0 y) (D i 1 y),hp 0,hp 1]
    · rw [setIntegral_const,Real.volume_real_Ioo_of_le hl,sub_zero,smul_eq_mul]
      exact mul_le_mul_of_nonneg_right hl' (sq_nonneg _)
  apply le_trans (he.trans (Finset.sum_le_sum (fun i _ => hf i)))
  simpa [C] using price h₀ hm

end Kpz.Profile.UniformColour.Certificate.Square.Variation
