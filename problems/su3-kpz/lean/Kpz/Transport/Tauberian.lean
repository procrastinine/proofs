import Kpz.ZeroMomentum.Split
import Kpz.Singlet.EulerScale
import Kpz.Transport.FiniteLevy
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# The density of a frequency measure at zero frequency

Let `μ` be a finite symmetric measure on the line and `κ_t(ω) = 2(1 - cos ωt)/ω²`. If `∫ κ_t dμ` grows linearly,
`∫ κ_t dμ / t → c > 0`, then `μ` has the density `c/(2π)` at frequency zero on every scale
(`tendsto_density_of_kernT`):

  `μ([ah, bh])/h → c (b - a)/(2π)`  as `h ↓ 0`, for all `a ≤ b`.

For a chain with a conserved charge `∫ κ_t dI_0` is the second moment of the charge profile, so diffusive growth of
the second moment gives the low-frequency density of the current measure.

The proof looks at the rescaled measures `ν_h(B) = μ(hB)/h`. The characteristic function of `κ_1 dν_h` is a second
difference of `a ↦ ∫ κ_a dν_h → c|a|` (`charFun_kern`), and the same formula for `(c/2π) dy` gives the limit. So
`κ_1 dν_h → κ_1 (c/2π) dy` weakly, by Lévy's theorem for finite measures (`tendsto_real_of_charFun`). Near zero
`κ_1` is close to `1`, and other intervals are reached by changing `h`.
-/

noncomputable section

open Filter Topology MeasureTheory Set
open scoped ENNReal

namespace Kpz.Transport

open Kpz.ZeroMomentum

/-! ### The kernel -/

lemma kernT_zero_time (ω : ℝ) : kernT 0 ω = 0 := by
  unfold kernT; split_ifs <;> simp

lemma kernT_neg_time (t ω : ℝ) : kernT (-t) ω = kernT t ω := by
  unfold kernT; rw [neg_sq, mul_neg, Real.cos_neg]

lemma kernT_abs (t ω : ℝ) : kernT |t| ω = kernT t ω := by
  rcases abs_choice t with h | h <;> rw [h]
  exact kernT_neg_time t ω

lemma kernT_scale (a : ℝ) {h : ℝ} (hh : 0 < h) (ω : ℝ) : kernT a (h⁻¹ * ω) = h ^ 2 * kernT (a / h) ω := by
  unfold kernT
  by_cases hω : ω = 0
  · rw [if_pos (by rw [hω, mul_zero]), if_pos hω]; field_simp
  · rw [if_neg (mul_ne_zero (inv_ne_zero hh.ne') hω), if_neg hω, show h⁻¹ * ω * a = ω * (a / h) by ring]
    field_simp

/-- `κ_1(y) cos(sy)` is a second difference of `a ↦ κ_a(y)`. -/
lemma kernT_mul_cos (s y : ℝ) :
    kernT 1 y * Real.cos (s * y) = (kernT (s + 1) y + kernT (s - 1) y - 2 * kernT s y) / 2 := by
  unfold kernT
  by_cases hy : y = 0
  · simp only [if_pos hy]; rw [hy, mul_zero, Real.cos_zero]; ring
  · simp only [if_neg hy]
    rw [mul_add y s 1, mul_sub y s 1, mul_one, Real.cos_add, Real.cos_sub, mul_comm s y]
    field_simp; ring

lemma integral_kernT_volume (a : ℝ) : ∫ y, kernT a y = 2 * Real.pi * |a| ∧ Integrable (kernT a) := by
  have e : kernT a =ᵐ[volume] fun y => (2 - 2 * Real.cos (a * y)) / y ^ 2 := by
    have h0 : ∀ᵐ y : ℝ, y ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [h0] with y hy
    unfold kernT; rw [ite_eq_right hy, mul_comm y a]; ring
  exact ⟨by rw [integral_congr_ae e]; exact Kpz.Singlet.integral_two_sub_two_cos_div_sq a,
    (Kpz.Singlet.integrable_two_sub_two_cos_div_sq a).congr e.symm⟩

/-- `κ_1 dν`. -/
def kernMeas (ν : Measure ℝ) : Measure ℝ := ν.withDensity fun y => ENNReal.ofReal (kernT 1 y)

lemma isFiniteMeasure_kernMeas {ν : Measure ℝ} (hint : Integrable (kernT 1) ν) : IsFiniteMeasure (kernMeas ν) :=
  isFiniteMeasure_withDensity_ofReal hint.2

lemma measurable_kern : Measurable fun y => ENNReal.ofReal (kernT 1 y) :=
  ENNReal.measurable_ofReal.comp (continuous_kernT 1).measurable

/-- An odd function has integral zero against a symmetric measure. -/
lemma integral_odd_eq_zero {ν : Measure ℝ} (hsym : ν.map (fun ω => -ω) = ν) {g : ℝ → ℝ} (hc : Continuous g)
    (hg : ∀ y, g (-y) = -g y) : ∫ y, g y ∂ν = 0 := by
  have h1 : ∫ y, g y ∂ν = ∫ y, g (-y) ∂ν := by
    calc ∫ y, g y ∂ν = ∫ y, g y ∂(ν.map fun ω => -ω) := by rw [hsym]
      _ = _ := integral_map measurable_neg.aemeasurable hc.aestronglyMeasurable
  simp only [hg, integral_neg] at h1
  linarith

lemma im_charFun (ν : Measure ℝ) [IsFiniteMeasure ν] (s : ℝ) : (charFun ν s).im = ∫ y, Real.sin (s * y) ∂ν := by
  have hi : Integrable (fun y : ℝ => Complex.exp (s * y * Complex.I)) ν :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun y => by
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  have h1 := Complex.imCLM.integral_comp_comm hi
  rw [Complex.imCLM_apply] at h1
  rw [charFun_apply_real, ← h1]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [Complex.imCLM_apply]
  rw [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- A finite measure whose sine transform vanishes is symmetric. -/
lemma map_neg_eq_of_sin {ν : Measure ℝ} [IsFiniteMeasure ν] (h : ∀ s : ℝ, ∫ y, Real.sin (s * y) ∂ν = 0) :
    ν.map (fun ω => -ω) = ν := by
  have e : (fun ω : ℝ => -ω) = fun ω : ℝ => (-1 : ℝ) * ω := by funext ω; ring
  rw [e]
  apply Measure.ext_of_charFun
  funext s
  rw [charFun_map_mul, neg_one_mul, charFun_neg]
  exact Complex.conj_eq_iff_im.2 ((im_charFun ν s).trans (h s))

/-- The cosine transform of `κ_1 dν` is a second difference of `a ↦ ∫ κ_a dν`. -/
lemma integral_kern_cos {ν : Measure ℝ} (hint : ∀ a, Integrable (kernT a) ν) (s : ℝ) :
    ∫ y, kernT 1 y * Real.cos (s * y) ∂ν =
      (∫ y, kernT (s + 1) y ∂ν + ∫ y, kernT (s - 1) y ∂ν - 2 * ∫ y, kernT s y ∂ν) / 2 := by
  simp only [kernT_mul_cos]
  have h1 := integral_sub ((hint (s + 1)).add (hint (s - 1))) ((hint s).const_mul 2)
  simp only [Pi.add_apply] at h1
  rw [integral_div, h1, integral_add (hint _) (hint _), integral_const_mul]

lemma charFun_kernMeas_eq (ν : Measure ℝ) (s : ℝ) : charFun (kernMeas ν) s =
    ∫ y, (((kernT 1 y * Real.cos (s * y) : ℝ) : ℂ) + ((kernT 1 y * Real.sin (s * y) : ℝ) : ℂ) * Complex.I) ∂ν := by
  rw [charFun_apply_real, kernMeas, integral_withDensity_eq_integral_toReal_smul measurable_kern
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have h1 : Complex.exp (s * y * Complex.I) = (Real.cos (s * y) : ℂ) + (Real.sin (s * y) : ℂ) * Complex.I := by
    rw [← Complex.ofReal_mul, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  simp only
  rw [ENNReal.toReal_ofReal (kernT_nonneg 1 y), Complex.real_smul, h1, Complex.ofReal_mul, Complex.ofReal_mul]
  ring

lemma integrable_kern_mul {ν : Measure ℝ} (hint : Integrable (kernT 1) ν) {f : ℝ → ℝ} (hf : Continuous f)
    (h1 : ∀ y, |f y| ≤ 1) : Integrable (fun y => kernT 1 y * f y) ν := by
  refine hint.mono' ((continuous_kernT 1).mul hf).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernT_nonneg 1 y)]
  exact mul_le_of_le_one_right (kernT_nonneg 1 y) (h1 y)

/-- For a symmetric measure `ν` the characteristic function of `κ_1 dν` is a second difference of
`a ↦ ∫ κ_a dν`. -/
lemma charFun_kern {ν : Measure ℝ} (hint : ∀ a, Integrable (kernT a) ν) (hsym : ν.map (fun ω => -ω) = ν) (s : ℝ) :
    charFun (kernMeas ν) s =
      (((∫ y, kernT (s + 1) y ∂ν + ∫ y, kernT (s - 1) y ∂ν - 2 * ∫ y, kernT s y ∂ν) / 2 : ℝ) : ℂ) := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun y => kernT 1 y * Real.cos (s * y) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun y => kernT 1 y * Real.sin (s * y) := ⟨_, rfl⟩
  have hc : Integrable f ν := hf ▸ integrable_kern_mul (hint 1) (by fun_prop) fun y => Real.abs_cos_le_one _
  have hs : Integrable g ν := hg ▸ integrable_kern_mul (hint 1) (by fun_prop) fun y => Real.abs_sin_le_one _
  have e0 : charFun (kernMeas ν) s = ∫ y, ((f y : ℂ) + (g y : ℂ) * Complex.I) ∂ν := by
    rw [charFun_kernMeas_eq, hf, hg]
  have e1 : ∫ y, f y ∂ν = _ := (congrArg (fun F : ℝ → ℝ => ∫ y, F y ∂ν) hf).trans (integral_kern_cos hint s)
  have e2 : ∫ y, g y ∂ν = 0 := (congrArg (fun F : ℝ → ℝ => ∫ y, F y ∂ν) hg).trans
    (integral_odd_eq_zero hsym ((continuous_kernT 1).mul (by fun_prop)) fun y => by
      have : kernT 1 (-y) = kernT 1 y := by unfold kernT; simp
      rw [this, mul_neg, Real.sin_neg]; ring)
  have e3 : ∫ y, ((f y : ℂ) + (g y : ℂ) * Complex.I) ∂ν =
      ((∫ y, f y ∂ν : ℝ) : ℂ) + ((∫ y, g y ∂ν : ℝ) : ℂ) * Complex.I := by
    have h1 : Integrable (fun y => (f y : ℂ)) ν := hc.ofReal (𝕜 := ℂ)
    have h2 : Integrable (fun y => (g y : ℂ)) ν := hs.ofReal (𝕜 := ℂ)
    rw [integral_add h1 (h2.mul_const _), integral_mul_const, integral_complex_ofReal, integral_complex_ofReal]
  rw [e0, e3, e2, e1, Complex.ofReal_zero, zero_mul, add_zero]

/-- Near zero `κ_1` is close to `1`: comparison of `κ_1 dν` with `ν` on a set where `κ_1 ≥ 1 - δ`. -/
lemma kernMeas_real_bounds {ν : Measure ℝ} {E : Set ℝ} (hE : MeasurableSet E) (hfin : ν E ≠ ⊤) {δ : ℝ}
    (hδ : ∀ y ∈ E, 1 - δ ≤ kernT 1 y) :
    (1 - δ) * ν.real E ≤ (kernMeas ν).real E ∧ (kernMeas ν).real E ≤ ν.real E := by
  have e : kernMeas ν E = ∫⁻ y in E, ENNReal.ofReal (kernT 1 y) ∂ν := withDensity_apply _ hE
  have h1 : kernMeas ν E ≤ ν E := by
    rw [e]
    refine (setLIntegral_mono' hE fun y _ => ?_).trans (by rw [setLIntegral_one] : _ = ν E).le
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((kernT_le 1 y).trans (by norm_num))
  have h2 : ENNReal.ofReal (1 - δ) * ν E ≤ kernMeas ν E := by
    rw [e, ← setLIntegral_const]
    exact setLIntegral_mono' hE fun y hy => ENNReal.ofReal_le_ofReal (hδ y hy)
  constructor
  · have h3 := ENNReal.toReal_mono (ne_top_of_le_ne_top hfin h1) h2
    rw [ENNReal.toReal_mul] at h3
    refine (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg).trans h3
    rw [ENNReal.toReal_ofReal']; exact le_max_left _ _
  · exact ENNReal.toReal_mono hfin h1

/-! ### Lévy's theorem for finite measures -/

/-- If the characteristic functions of finite measures converge to that of a nonzero finite measure, the measures of
sets with null boundary converge. -/
lemma tendsto_real_of_charFun {ρ : ℕ → Measure ℝ} [∀ n, IsFiniteMeasure (ρ n)] {σ : Measure ℝ} [IsFiniteMeasure σ]
    (h0 : σ ≠ 0) (h : ∀ s, Tendsto (fun n => charFun (ρ n) s) atTop (𝓝 (charFun σ s))) {E : Set ℝ}
    (hE : σ (frontier E) = 0) : Tendsto (fun n => (ρ n).real E) atTop (𝓝 (σ.real E)) := by
  let P : ℕ → FiniteMeasure ℝ := fun n => ⟨ρ n, inferInstance⟩
  let Q : FiniteMeasure ℝ := ⟨σ, inferInstance⟩
  have hQ : Q ≠ 0 := fun h' => h0 (congrArg Subtype.val h')
  have hQm : Q.mass ≠ 0 := (FiniteMeasure.mass_ne_zero_iff Q).2 hQ
  have ht : Tendsto P atTop (𝓝 Q) := tendsto_finite_of_charFun h
  obtain ⟨hw,hm₀⟩ := (FiniteMeasure.tendsto_normalize_iff_tendsto hQ).mpr ht
  have hm := (NNReal.continuous_coe.tendsto _).comp hm₀
  have hf : Q.normalize (frontier E) = 0 := by
    have h1 := Q.self_eq_mass_mul_normalize (frontier E)
    have h2 : Q (frontier E) = 0 := by
      show ((σ (frontier E)).toNNReal) = 0
      rw [hE]; rfl
    rw [h2] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left hQm
  have h1 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hw hf
  have h2 := hm.mul ((NNReal.continuous_coe.tendsto _).comp h1)
  have e : ∀ R : FiniteMeasure ℝ, (R.mass : ℝ) * (R.normalize E : ℝ) = (R : Measure ℝ).real E := fun R => by
    rw [← NNReal.coe_mul, ← R.self_eq_mass_mul_normalize E]; rfl
  rw [show σ.real E = _ from (e Q).symm]
  exact h2.congr fun n => e (P n)

/-! ### The density at frequency zero -/

/-- The measure `B ↦ μ(hB)/h`. -/
def zoom (μ : Measure ℝ) (h : ℝ) : Measure ℝ := ENNReal.ofReal h⁻¹ • μ.map fun ω => h⁻¹ * ω

instance (μ : Measure ℝ) [IsFiniteMeasure μ] (h : ℝ) : IsFiniteMeasure (zoom μ h) := by
  unfold zoom
  have : IsFiniteMeasure (μ.map fun ω => h⁻¹ * ω) := Measure.isFiniteMeasure_map _ _
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

lemma zoom_real_Icc (μ : Measure ℝ) {h : ℝ} (hh : 0 < h) (a b : ℝ) :
    (zoom μ h).real (Icc a b) = μ.real (Icc (a * h) (b * h)) / h := by
  have e : (fun ω => h⁻¹ * ω) ⁻¹' Icc a b = Icc (a * h) (b * h) := by
    ext ω
    simp only [mem_preimage, mem_Icc]
    rw [inv_mul_eq_div, le_div_iff₀ hh, div_le_iff₀ hh]
  unfold zoom
  rw [measureReal_def, smul_apply, Measure.map_apply (by fun_prop) measurableSet_Icc, e, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), measureReal_def, inv_mul_eq_div]

lemma zoom_symm {μ : Measure ℝ} (hsym : μ.map (fun ω => -ω) = μ) (h : ℝ) :
    (zoom μ h).map (fun ω => -ω) = zoom μ h := by
  unfold zoom
  rw [Measure.map_smul _ measurable_neg.aemeasurable, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  conv_rhs => rw [← hsym]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext ω
  simp only [Function.comp_apply, mul_neg]

lemma integral_kernT_zoom (μ : Measure ℝ) {h : ℝ} (hh : 0 < h) (a : ℝ) :
    ∫ y, kernT a y ∂(zoom μ h) = h * ∫ ω, kernT (a / h) ω ∂μ := by
  unfold zoom
  rw [integral_smul_measure, integral_map (by fun_prop) (continuous_kernT a).aestronglyMeasurable,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  simp only [kernT_scale a hh]
  rw [integral_const_mul]
  field_simp

lemma integrable_kernT {ν : Measure ℝ} [IsFiniteMeasure ν] (a : ℝ) : Integrable (kernT a) ν :=
  (integrable_const (a ^ 2)).mono' (continuous_kernT a).aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (kernT_nonneg a ω)]; exact kernT_le a ω)

/-- **The density at frequency zero.** If `μ` is a finite symmetric measure and `∫ κ_t dμ / t → c > 0` as `t → ∞`,
then `μ([ah, bh])/h → c(b - a)/(2π)` as `h ↓ 0` for all `a ≤ b`. -/
theorem tendsto_density_of_kernT {μ : Measure ℝ} [IsFiniteMeasure μ] (hsym : μ.map (fun ω => -ω) = μ) {c : ℝ}
    (hc : 0 < c) (hlim : Tendsto (fun t => (∫ ω, kernT t ω ∂μ) / t) atTop (𝓝 c)) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun h => μ.real (Icc (a * h) (b * h)) / h) (𝓝[>] 0) (𝓝 (c * (b - a) / (2 * Real.pi))) := by
  have hπ := Real.pi_pos
  -- the limit measure
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Measure ℝ, ℓ = ENNReal.ofReal (c / (2 * Real.pi)) • volume := ⟨_, rfl⟩
  have hc' : 0 < c / (2 * Real.pi) := by positivity
  have hℓi : ∀ x, Integrable (kernT x) ℓ := fun x => by
    rw [hℓ]; exact (integral_kernT_volume x).2.smul_measure ENNReal.ofReal_ne_top
  have hℓv : ∀ x, ∫ y, kernT x y ∂ℓ = c * |x| := fun x => by
    rw [hℓ, integral_smul_measure, (integral_kernT_volume x).1, ENNReal.toReal_ofReal hc'.le, smul_eq_mul]
    field_simp
  have hℓs : ℓ.map (fun ω => -ω) = ℓ := by
    rw [hℓ, Measure.map_smul _ measurable_neg.aemeasurable]; congr 1; exact Measure.map_neg_eq_self volume
  have hℓI : ∀ {x y : ℝ}, x ≤ y → ℓ.real (Icc x y) = c / (2 * Real.pi) * (y - x) := fun {x y} hxy => by
    rw [hℓ, measureReal_def, smul_apply, Real.volume_Icc, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc'.le, ENNReal.toReal_ofReal (by linarith)]
  have : IsFiniteMeasure (kernMeas ℓ) := isFiniteMeasure_kernMeas (hℓi 1)
  have hℓ0 : kernMeas ℓ ≠ 0 := fun h' => by
    have h1 := charFun_kern hℓi hℓs 0
    rw [h', hℓv, hℓv, hℓv] at h1
    simp at h1
    exact hc.ne (by exact_mod_cast h1)
  -- the convergence of the kernel integrals
  have hK : ∀ x, Tendsto (fun h => h * ∫ ω, kernT (x / h) ω ∂μ) (𝓝[>] 0) (𝓝 (c * |x|)) := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp [kernT_zero_time]
    have hx' : 0 < |x| := abs_pos.2 hx
    have h1 : Tendsto (fun h : ℝ => |x| / h) (𝓝[>] 0) atTop := by
      simp only [div_eq_mul_inv]
      exact tendsto_inv_nhdsGT_zero.const_mul_atTop hx'
    have h2 := (hlim.comp h1).mul_const |x|
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : (0 : ℝ) < h := hh
    simp only [Function.comp_apply]
    have e : ∀ ω, kernT (x / h) ω = kernT (|x| / h) ω := fun ω => by
      rw [← kernT_abs (x / h), abs_div, abs_of_pos hh']
    simp only [e]
    field_simp
  -- the weak limit
  have hweak : ∀ {x y : ℝ}, Tendsto (fun h => (kernMeas (zoom μ h)).real (Icc x y)) (𝓝[>] 0)
      (𝓝 ((kernMeas ℓ).real (Icc x y))) := fun {x y} => by
    refine tendsto_of_seq_tendsto fun u hu => ?_
    have : ∀ n, IsFiniteMeasure (kernMeas (zoom μ (u n))) := fun n => isFiniteMeasure_kernMeas (integrable_kernT 1)
    refine tendsto_real_of_charFun (ρ := fun n => kernMeas (zoom μ (u n))) hℓ0 (fun s => ?_) ?_
    · rw [charFun_kern hℓi hℓs, hℓv, hℓv, hℓv]
      have h1 := ((((hK (s + 1)).add (hK (s - 1))).sub ((hK s).const_mul 2)).div_const 2).comp hu
      refine ((Complex.continuous_ofReal.tendsto _).comp h1).congr' ?_
      filter_upwards [hu.eventually self_mem_nhdsWithin] with n hn
      rw [charFun_kern (fun a => integrable_kernT a) (zoom_symm hsym _), integral_kernT_zoom μ hn,
        integral_kernT_zoom μ hn, integral_kernT_zoom μ hn]
      rfl
    · have h1 : kernMeas ℓ ≪ volume := (withDensity_absolutelyContinuous _ _).trans (by
        rw [hℓ]; exact Measure.smul_absolutelyContinuous)
      refine h1 ?_
      rcases lt_or_ge y x with h | h
      · rw [Icc_eq_empty (not_le.2 h), frontier_empty, measure_empty]
      · rw [frontier_Icc h]
        exact (Set.toFinite _).measure_zero _
  -- every scale
  have hscale : ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ Icc (ε * a) (ε * b), 1 - δ ≤ kernT 1 y := fun δ hδ => by
    have h1 : ∀ᶠ y in 𝓝 (0 : ℝ), 1 - δ < kernT 1 y := by
      refine (continuous_kernT 1).continuousAt.eventually (lt_mem_nhds ?_)
      have : kernT 1 0 = 1 := by unfold kernT; simp
      rw [this]; linarith
    obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 h1
    have hden : 0 < |a| + |b| + 1 := by positivity
    refine ⟨η / (|a| + |b| + 1), by positivity, fun y hy => (h2 ?_).le⟩
    rw [Real.dist_eq, sub_zero]
    obtain ⟨ε, hε⟩ : ∃ ε, ε = η / (|a| + |b| + 1) := ⟨_, rfl⟩
    have hε0 : 0 < ε := by rw [hε]; positivity
    have hεη : ε * (|a| + |b| + 1) = η := by rw [hε]; field_simp
    rw [← hε] at hy
    have h3 : ε * -|a| ≤ ε * a := mul_le_mul_of_nonneg_left (neg_abs_le a) hε0.le
    have h4 : ε * b ≤ ε * |b| := mul_le_mul_of_nonneg_left (le_abs_self b) hε0.le
    have h5 : 0 ≤ ε * |a| := by positivity
    have h6 : 0 ≤ ε * |b| := by positivity
    rw [abs_lt]; constructor <;> nlinarith [hy.1, hy.2]
  have hbound : ∀ δ : ℝ, 0 < δ → ∃ (R : ℝ) (v : ℝ → ℝ), Tendsto v (𝓝[>] 0) (𝓝 R) ∧
      (1 - δ) * (c * (b - a) / (2 * Real.pi)) ≤ R ∧ R ≤ c * (b - a) / (2 * Real.pi) ∧
      ∀ h, 0 < h → (1 - δ) * (μ.real (Icc (a * h) (b * h)) / h) ≤ v h ∧ v h ≤ μ.real (Icc (a * h) (b * h)) / h :=
    fun δ hδ => by
    obtain ⟨ε, hε, hker⟩ := hscale δ hδ
    have hle : ε * a ≤ ε * b := mul_le_mul_of_nonneg_left hab hε.le
    refine ⟨ε⁻¹ * (kernMeas ℓ).real (Icc (ε * a) (ε * b)),
      fun h => ε⁻¹ * (kernMeas (zoom μ (h / ε))).real (Icc (ε * a) (ε * b)), ?_, ?_, ?_, fun h hh => ?_⟩
    · refine ((hweak (x := ε * a) (y := ε * b)).comp (g := _) (f := fun h : ℝ => h / ε) ?_).const_mul _
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun h : ℝ => h / ε) (𝓝 0) (𝓝 (0 / ε)) := (continuous_id.div_const ε).tendsto 0
        rw [zero_div] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with h hh
        exact div_pos hh hε
    · have h1 := (kernMeas_real_bounds (ν := ℓ) measurableSet_Icc (by
        rw [hℓ, smul_apply, Real.volume_Icc]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        hker).1
      rw [hℓI hle] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.2 hε).le
      refine (le_of_eq ?_).trans h2
      field_simp
    · have h1 := (kernMeas_real_bounds (ν := ℓ) measurableSet_Icc (by
        rw [hℓ, smul_apply, Real.volume_Icc]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        hker).2
      rw [hℓI hle] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.2 hε).le
      refine h2.trans (le_of_eq ?_)
      field_simp
    · have hhε : 0 < h / ε := by positivity
      have h1 := kernMeas_real_bounds (ν := zoom μ (h / ε)) measurableSet_Icc (measure_ne_top _ _) hker
      rw [zoom_real_Icc μ hhε, show ε * a * (h / ε) = a * h by field_simp, show ε * b * (h / ε) = b * h by field_simp]
        at h1
      have h2 := mul_le_mul_of_nonneg_left h1.1 (inv_pos.2 hε).le
      have h3 := mul_le_mul_of_nonneg_left h1.2 (inv_pos.2 hε).le
      refine ⟨(le_of_eq ?_).trans h2, h3.trans (le_of_eq ?_)⟩ <;> field_simp
  obtain ⟨L, hL⟩ : ∃ L, L = c * (b - a) / (2 * Real.pi) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; exact div_nonneg (mul_nonneg hc.le (by linarith)) (by positivity)
  rw [← hL] at hbound ⊢
  refine tendsto_order.2 ⟨fun l hl => ?_, fun m hm => ?_⟩
  · obtain ⟨δ, hδ, h1⟩ : ∃ δ : ℝ, 0 < δ ∧ l < (1 - δ) * L := by
      refine ⟨(L - l) / (2 * (L + 1)), by apply div_pos <;> linarith, ?_⟩
      have : (L - l) / (2 * (L + 1)) * L ≤ (L - l) / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]
        nlinarith
      nlinarith
    obtain ⟨R, v, hv, hR, _, hb⟩ := hbound δ hδ
    filter_upwards [hv.eventually (lt_mem_nhds (h1.trans_le hR)), self_mem_nhdsWithin] with h hh hh0
    exact hh.trans_le (hb h hh0).2
  · have hm0 : 0 < m := hL0.trans_lt hm
    obtain ⟨δ, hδ, hδ1, h1⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ L < (1 - δ) * m := by
      refine ⟨(m - L) / (2 * m), by apply div_pos <;> linarith, ?_, ?_⟩
      · rw [div_lt_one (by linarith)]; linarith
      · have : (m - L) / (2 * m) * m = (m - L) / 2 := by field_simp
        nlinarith
    obtain ⟨R, v, hv, _, hR, hb⟩ := hbound δ hδ
    filter_upwards [hv.eventually (gt_mem_nhds (hR.trans_lt h1)), self_mem_nhdsWithin] with h hh hh0
    have h2 := (hb h hh0).1.trans_lt hh
    exact lt_of_mul_lt_mul_left h2 (by linarith)

end Kpz.Transport
