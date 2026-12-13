module

public import Kpz.Profile.WaveSquareControl
public import Kpz.Profile.WaveSquareTop
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Testing the extreme singular values with one random vector

A uniform unit vector has a beta distributed squared coordinate along
any prescribed unit direction. Test the quadratic form on an independent
vector and keep just the coordinate along a top eigenvector. The test
works for both the Gram matrix and its inverse.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Square

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {g : Ω → ℝ} {Z : Ω → Ξ → ℝ} {p q D l : ℕ} {R C : ℝ}

/-- A probe is the squared length obtained by applying a matrix to
an independent uniform unit vector. In the inverse test the matrix is
the adjoint of the projection's left pseudoinverse. -/
structure Probe (μ : Measure Ω) (ν : Measure Ξ) (p : ℕ)
    (g : Ω → ℝ) (Z : Ω → Ξ → ℝ) : Prop where
  measurable : AEStronglyMeasurable g μ
  joint : Measurable (Function.uncurry Z)
  nonneg : ∀ ω ξ, 0 ≤ Z ω ξ
  sample : ∃ X : Ξ → Fin p → ℂ, UnitaryLaw ν X ∧
    ∀ᵐ ω ∂μ, ∃ (d : ℕ) (M : Matrix (Fin d) (Fin p) ℂ), 0 < d ∧ g ω = ‖M‖ ∧
      ∀ᵐ ξ ∂ν, Z ω ξ = ∑ i, ‖(M *ᵥ X ξ) i‖^2

namespace Probe

omit [IsProbabilityMeasure μ] in
/-- Choosing a maximizing direction after fixing the matrix requires
no measurability of that choice. -/
theorem direction (h : Probe μ ν p g Z) :
    ∀ᵐ ω ∂μ, ∃ f : Ξ → ℝ, BetaLaw ν f 1 p ∧
      ∀ᵐ ξ ∂ν, 0 ≤ f ξ ∧ (g ω)^2 * f ξ ≤ Z ω ξ := by
  obtain ⟨X,hX,hM⟩ := h.sample
  filter_upwards [hM] with ω hω
  obtain ⟨d,M,hd,hg,he⟩ := hω
  obtain ⟨f,hf,ht⟩ := hX.top hd M
  refine ⟨f,hf,?_⟩
  filter_upwards [he] with ξ hξ
  rw [hg,hξ]
  exact ht ξ

theorem estimate (h : Probe μ ν p g Z) (hl : 0 < l)
    (ht : ∀ᵐ ξ ∂ν, Integrable (fun ω => (Z ω ξ)^l) μ ∧
      (∫ ω, (Z ω ξ)^l ∂μ) ≤ C^l)
    (hr : 0 ≤ R) (hc : C ≤ R^2 * (l/(Real.exp 1 * ((p:ℝ)+l))))
    (hc₀ : 0 ≤ C) :
    Control μ (2*l) g R := by
  let c : ℝ := l/(Real.exp 1 * ((p:ℝ)+l))
  have hc' : 0 < c := by unfold c; positivity
  let F : Ω → Ξ → ℝ := fun ω ξ => (Z ω ξ)^l
  have hn (ω : Ω) (ξ : Ξ) : 0 ≤ F ω ξ := pow_nonneg (h.nonneg ω ξ) _
  have hm' : StronglyMeasurable (Function.uncurry F) := (h.joint.pow_const _).stronglyMeasurable
  have hm := hm'.aestronglyMeasurable (μ:=μ.prod ν)
  have hi : Integrable (Function.uncurry F) (μ.prod ν) := by
    refine (integrable_prod_iff' hm).mpr ⟨ht.mono (fun _ h => h.1),
      (integrable_const (C^l)).mono' hm'.norm.integral_prod_left'.aestronglyMeasurable ?_⟩
    filter_upwards [ht] with ξ hx
    change ‖∫ ω, ‖F ω ξ‖ ∂μ‖ ≤ C^l
    simp only [Real.norm_of_nonneg (hn _ ξ),
      Real.norm_of_nonneg (integral_nonneg fun ω => hn ω ξ)]
    exact hx.2
  have hd : ∀ᵐ ω ∂μ, ‖g ω‖^(2*l) ≤ (∫ ξ, F ω ξ ∂ν) / c^l := by
    filter_upwards [h.direction,(integrable_prod_iff hm).mp hi |>.1] with ω hω hF
    obtain ⟨f,hβ,hf⟩ := hω
    rw [le_div_iff₀ (by positivity),pow_mul,Real.norm_eq_abs,sq_abs]
    refine (mul_le_mul_of_nonneg_left (hβ.coordinate l) (by positivity :
      0 ≤ ((g ω)^2)^l)).trans ?_
    rw [← integral_const_mul]
    apply integral_mono_ae ((hβ.moment l).1.const_mul _) hF
    filter_upwards [hf] with ξ hx
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) hx.1) hx.2 l
  have hJ := hi.integral_prod_left.div_const (c^l)
  refine Control.of_power (by positivity) hr h.measurable
    (hJ.mono' (h.measurable.norm.pow _) ?_) ?_
  · filter_upwards [hd] with ω hω
    rwa [Real.norm_of_nonneg (by positivity : 0 ≤ ‖g ω‖^(2*l))]
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity) hJ hd).trans
  change (∫ ω, (∫ ξ, F ω ξ ∂ν) / c^l ∂μ) ≤ R^(2*l)
  rw [integral_div,integral_integral_swap hi,div_le_iff₀ (by positivity),pow_mul,← mul_pow]
  apply le_trans _ (pow_le_pow_left₀ hc₀ hc l)
  simpa using integral_mono_ae hi.integral_prod_right (integrable_const (C^l))
    (ht.mono fun _ h => h.2)

theorem upper (h : Probe μ ν p g Z) (hD : 0 < D) (hl : 0 < l)
    (ht : ∀ᵐ ξ ∂ν, BetaLaw μ (fun ω => Z ω ξ) q D)
    (hr : 0 ≤ R) (hb : Real.exp 1 * (p+(l:ℝ)) * (q+(l:ℝ)) ≤ R^2 * D * l) :
    Control μ (2*l) g R := by
  refine h.estimate hl (ht.mono fun _ hβ => hβ.moment l) hr ?_ (by positivity)
  field_simp
  linarith only [hb]

theorem lower (h : Probe μ ν p g Z) (hp : 0 < p)
    (hj : 2 ≤ q-p) (hl : l = (q-p)/2)
    (ht : ∀ᵐ ξ ∂ν, ∃ Y : Ω → ℝ, BetaLaw μ Y (q-p+1) (D-p+1) ∧
      ∀ᵐ ω ∂μ, Z ω ξ = (Y ω)⁻¹) :
    Control μ (2*l) g (4 * √((D:ℝ)*q) / (q-p:ℝ)) := by
  have hl₀ : 0 < l := by omega
  have hl₁ : l < q-p+1 := by omega
  have hj₀ : 0 < (q:ℝ)-p := sub_pos.mpr (by exact_mod_cast (show p < q by omega))
  have hc : 0 < ((q:ℝ)-p+1)-l := by
    have h' : (l:ℝ) < (q:ℝ)-p+1 := by
      have h : (l:ℝ)+p < q+1 := by exact_mod_cast (show l+p < q+1 by omega)
      linarith
    exact sub_pos.mpr h'
  refine h.estimate (C:=D/(((q:ℝ)-p+1)-l)) hl₀ ?_ (by positivity) ?_ (by positivity)
  · filter_upwards [ht] with ξ hξ
    obtain ⟨Y,hβ,hy⟩ := hξ
    have hβ' := hβ.inverse_power hl₁
    have he : (fun ω => Z ω ξ ^ l) =ᵐ[μ] (fun ω => (Y ω)⁻¹ ^ l) :=
      hy.mono (fun _ h => congrArg (·^l) h)
    refine ⟨hβ'.1.congr he.symm, (integral_congr_ae he).trans_le (hβ'.2.trans ?_)⟩
    have hD := hβ.size
    rw [Nat.cast_add (q-p) 1,Nat.cast_sub (show p ≤ q by omega),Nat.cast_one]
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (by exact_mod_cast (show D-p+1 ≤ D by omega)) hc.le) _
  have hq : (p:ℝ)+l ≤ q := by exact_mod_cast (show p+l ≤ q by omega)
  have hl₂ : 2*(l:ℝ) ≤ (q:ℝ)-p := by
    rw [le_sub_iff_add_le]; exact_mod_cast (show 2*l+p ≤ q by omega)
  have hl₃ : (q:ℝ)-p ≤ 2*l+1 := by
    rw [sub_le_iff_le_add]; exact_mod_cast (show q ≤ 2*l+1+p by omega)
  have hv : 3*((q:ℝ)-p)^2 ≤ 16*l*((q:ℝ)-p+1-l) := by
    have hl₄ : 1 ≤ (l:ℝ) := by exact_mod_cast (show 1 ≤ l from hl₀)
    linarith only [hl₃,hl₄,sq_nonneg ((q:ℝ)-p),
      mul_nonneg (sub_nonneg.mpr hl₂) (sub_nonneg.mpr hl₃)]
  have hu : Real.exp 1 * (p+(l:ℝ)) ≤ 3*(q:ℝ) :=
    mul_le_mul Real.exp_one_lt_three.le hq (by positivity) (by norm_num)
  rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ D*((q:ℝ)-p)^2 by positivity),
    mul_le_mul_of_nonneg_left hv (show 0 ≤ D*(q:ℝ) by positivity)]

end Probe

end Kpz.Profile.UniformColour.Certificate.Square


