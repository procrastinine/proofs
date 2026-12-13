module

public import Squeezing.PairFrequencyOneUniformKernel

@[expose] public section

/-!
# Uniform convergence of the nonlinear response sums

The limiting integral is taken at the same field as the discrete
sum. The error tends to zero even if the field varies without an
upper bound or a limiting value.
-/

noncomputable section
namespace Squeezing.PairNoise.Frequency.One
open Filter MeasureTheory Set
open scoped Topology

def fieldIntegral (f : ℝ → ℝ) (γ y : ℝ) := ∫ v in Ioi (0:ℝ), v^γ * f (v^2+y)

def envelopeArea (m : ℕ) (γ : ℝ) :=
  ∫ x in Ioi (0:ℝ), majorant 10 0 (decay m γ) x

variable {m : ℕ} {f : ℝ → ℝ} {γ y : ℝ}

theorem integral_shape (f : ℝ → ℝ) (hγ : 0 < γ) (y : ℝ) :
    (∫ x in Ioi (0:ℝ), integrand f γ y x) = γ*fieldIntegral f γ y := by
  rw [fieldIntegral,← integral_comp_rpow_Ioi_of_pos hγ,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  dsimp only
  rw [smul_eq_mul,integrand,←Real.rpow_mul hv.le,mul_one_div_cancel hγ.ne',Real.rpow_one,
    Real.rpow_sub_one hv.ne']
  field_simp [hv.ne']

namespace Controlled

theorem sum_bound (h : Controlled f m) (hγ : 0 < γ) (hu : γ < 2*m+1)
    (hy : 0 ≤ y) (d : ℕ) {b : ℝ} (hb : 0 < b) :
    |sum d b (integrand f γ y)| ≤ envelopeArea m γ := by
  have he := h.shape_envelope hγ hu hy
  rw [←sample_integral d hb,←Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le he.integrable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact sample_bound d hb he hx

theorem integral_bound (h : Controlled f m) (hγ : 0 < γ) (hu : γ < 2*m+1)
    (hy : 0 ≤ y) : |γ*fieldIntegral f γ y| ≤ envelopeArea m γ := by
  have he := h.shape_envelope hγ hu hy
  rw [←integral_shape f hγ,←Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le he.integrable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact he.bounded x x hx le_rfl

theorem uniform_error {ι : Type*} {p : Filter ι} [p.IsCountablyGenerated]
    {Y b : ι → ℝ} {d : ι → ℕ} (h : Controlled f m) (hγ : 0 < γ) (hu : γ < 2*m+1)
    (hy : ∀ᶠ i in p, 0 ≤ Y i) (hp : ∀ᶠ i in p, 0 < b i) (hb : Tendsto b p (𝓝 0))
    (hw : Tendsto (fun i => (d i:ℝ)*b i) p atTop) :
    Tendsto (fun i => sum (d i) (b i) (integrand f γ (Y i)) - γ*fieldIntegral f γ (Y i))
      p (𝓝 0) := by
  let E := majorant 10 0 (decay m γ)
  have he : IntegrableOn E (Ioi 0) := (h.shape_envelope hγ hu le_rfl).integrable
  let D := fun i x => sample (d i) (b i) (integrand f γ (Y i)) x - integrand f γ (Y i) x
  have ht : Tendsto (fun i => ∫ x in Ioi (0:ℝ), D i x) p
      (𝓝 (∫ _x in Ioi (0:ℝ), (0:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => E x+E x)
    · filter_upwards [hy] with i hi
      exact (sample_measurable _ _ _).aestronglyMeasurable.sub
        (integrable (h.shape_envelope hγ hu hi)).aestronglyMeasurable
    · filter_upwards [hy,hp] with i hi hi'
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hs := h.shape_envelope hγ hu hi
      exact (norm_sub_le _ _).trans
        (add_le_add (sample_bound _ hi' hs hx) (hs.bounded x x hx le_rfl))
    · exact he.add he
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact h.sample_limit hγ hx hy hp hb hw
  rw [integral_zero] at ht
  apply ht.congr'
  filter_upwards [hy,hp] with i hi hi'
  have hs := h.shape_envelope hγ hu hi
  have hiD : IntegrableOn (sample (d i) (b i) (integrand f γ (Y i))) (Ioi 0) := by
    apply Integrable.mono' hs.integrable (sample_measurable _ _ _).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact sample_bound _ hi' hs hx
  unfold D
  rw [integral_sub hiD (integrable hs),sample_integral _ hi',integral_shape f hγ]

theorem scaled_error {ι : Type*} {p : Filter ι} [p.IsCountablyGenerated]
    {Y b a : ι → ℝ} {A : ℝ} {d : ι → ℕ} (h : Controlled f m) (hγ : 0 < γ)
    (hu : γ < 2*m+1) (hy : ∀ᶠ i in p, 0 ≤ Y i) (hp : ∀ᶠ i in p, 0 < b i)
    (hb : Tendsto b p (𝓝 0)) (hw : Tendsto (fun i => (d i:ℝ)*b i) p atTop)
    (ha : Tendsto a p (𝓝 A)) :
    Tendsto (fun i => a i*sum (d i) (b i) (integrand f γ (Y i)) -
      A*γ*fieldIntegral f γ (Y i)) p (𝓝 0) := by
  have ht := (h.uniform_error hγ hu hy hp hb hw).const_mul A
  have hx : Tendsto (fun i => (a i-A)*sum (d i) (b i) (integrand f γ (Y i))) p (𝓝 0) := by
    have hk := (ha.sub_const A).abs.mul_const (envelopeArea m γ)
    rw [sub_self,abs_zero,zero_mul] at hk
    apply squeeze_zero_norm' _ hk
    filter_upwards [hy,hp] with i hi hi'
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (h.sum_bound hγ hu hi _ hi') (abs_nonneg _)
  have hz := hx.add ht
  rw [mul_zero,add_zero] at hz
  apply hz.congr
  intro i
  ring

end Controlled

end Squeezing.PairNoise.Frequency.One
