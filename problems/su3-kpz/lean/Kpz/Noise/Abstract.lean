import Mathlib.Analysis.InnerProductSpace.Basic

/-! The Schur complement and the variational bound of thm:noise-diffusion in an
abstract Hilbert space.

Let `∇ : E → F` be a linear map between complex inner product spaces with adjoint `∇*`, and let
`T` be a skew-adjoint map on `F` with `T² = -a²`. The generator is `G = -∇*(1 - T)∇`
(eq:noise-grad). Let `e` be a unit vector with `∇*∇ e = |δ|² e` and
`⟪∇e, T∇e⟫ = 0`, let `w > 0`, and let `Y` solve `(w - G) Y = e` with `⟪e, Y⟫` real. Then

  `⟪e, Y⟫ = 1 / (w + |δ|² (1 + M))`, `0 ≤ M ≤ a²`,

and for every `f ⊥ e`, with `h = δ⁻¹ T∇e`,

  `a² - M ≤ (1 + a²) ‖∇f - h‖² + w ‖f‖²`.

This is eq:noise-schur together with the variational bound and the test of the
corrector (proof of thm:noise-diffusion). The proof below uses only the vector `Y`: no inverse or square root
of an operator appears. Writing `Y = g (e + δ u)` with `u ⊥ e` and `p = ∇u`, the equation for `Y`
tested against `e`, `u` and `f` gives `M = ⟪h, p⟫ = w‖u‖² + ‖p‖²`,
`a² - M = ‖p - h‖² + w‖u‖²` and `a² - M = w⟪f, u⟫ + ⟪(1 + T)(∇f - h), p - h⟫`; the bound is then
the Cauchy--Schwarz inequality. -/

noncomputable section
open ComplexConjugate
open scoped InnerProductSpace

namespace Kpz.Noise

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem inner_self_ofReal (x : E) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; norm_cast

/-- A skew-adjoint map has purely imaginary diagonal matrix elements. -/
theorem re_inner_skew {T : F →ₗ[ℂ] F} (hT : ∀ u u', ⟪T u, u'⟫_ℂ = -⟪u, T u'⟫_ℂ) (u : F) :
    (⟪u, T u⟫_ℂ).re = 0 := by
  have h1 := hT u u
  have h2 : (⟪T u, u⟫_ℂ).re = (⟪u, T u⟫_ℂ).re := by
    rw [← inner_conj_symm, Complex.conj_re]
  rw [h1, Complex.neg_re] at h2
  linarith

/-- The Schur complement and the variational bound (proof of thm:noise-diffusion). -/
theorem schur_variational
    (grad : E →ₗ[ℂ] F) (gradS : F →ₗ[ℂ] E) (T : F →ₗ[ℂ] F) (a : ℝ)
    (hadj : ∀ x u, ⟪grad x, u⟫_ℂ = ⟪x, gradS u⟫_ℂ)
    (hT : ∀ u u', ⟪T u, u'⟫_ℂ = -⟪u, T u'⟫_ℂ)
    (hT2 : ∀ u, T (T u) = -((a : ℂ) ^ 2) • u)
    (e : E) (he : ‖e‖ = 1) (δ : ℂ) (hδ : δ ≠ 0)
    (heig : gradS (grad e) = ((‖δ‖ ^ 2 : ℝ) : ℂ) • e)
    (hvh : ⟪grad e, T (grad e)⟫_ℂ = 0)
    (w : ℝ) (hw : 0 < w) (Y : E)
    (hY : (w : ℂ) • Y + gradS (grad Y - T (grad Y)) = e)
    (hreal : (⟪e, Y⟫_ℂ).im = 0) :
    ∃ M : ℝ, ⟪e, Y⟫_ℂ = ((1 / (w + ‖δ‖ ^ 2 * (1 + M)) : ℝ) : ℂ) ∧ 0 ≤ M ∧ M ≤ a ^ 2 ∧
      ∀ f : E, ⟪e, f⟫_ℂ = 0 →
        a ^ 2 - M ≤ (1 + a ^ 2) * ‖grad f - δ⁻¹ • T (grad e)‖ ^ 2 + w * ‖f‖ ^ 2 := by
  have hee : ⟪e, e⟫_ℂ = 1 := by
    rw [inner_self_ofReal, he]; norm_num
  have hκ : (0 : ℝ) < ‖δ‖ ^ 2 := by positivity
  have hδc : conj δ ≠ 0 := by simpa using hδ
  have hδδ : conj δ * δ = ((‖δ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']; norm_cast
  set g : ℂ := ⟪e, Y⟫_ℂ with hg
  -- positivity of `g`
  have hYne : Y ≠ 0 := by
    rintro rfl
    simp only [smul_zero, map_zero, sub_zero, add_zero] at hY
    rw [← hY, norm_zero] at he
    exact zero_ne_one he
  have hgpos : 0 < g.re := by
    have h1 : ⟪Y, (w : ℂ) • Y + gradS (grad Y - T (grad Y))⟫_ℂ = ⟪Y, e⟫_ℂ := by rw [hY]
    rw [inner_add_right, inner_smul_right, ← hadj, inner_sub_right,
      inner_self_ofReal, inner_self_ofReal] at h1
    have h2 := congrArg Complex.re h1
    have h3 : (⟪Y, e⟫_ℂ).re = g.re := by rw [hg, ← inner_conj_symm, Complex.conj_re]
    rw [h3] at h2
    have h4 := re_inner_skew hT (grad Y)
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at h2
    rw [h4] at h2
    have h7 : 0 < ‖Y‖ ^ 2 := by positivity
    have h8 : 0 ≤ ‖grad Y‖ ^ 2 := by positivity
    nlinarith
  have hgre : g = (g.re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using hreal
  have hg0 : g ≠ 0 := by
    intro h
    rw [h] at hgpos
    simp at hgpos
  -- the normalized solution and its decomposition
  set v : F := δ⁻¹ • grad e with hv
  set h : F := T v with hh
  set u : E := δ⁻¹ • (g⁻¹ • Y - e) with hu
  set p : F := grad u with hp
  have hhdef : δ⁻¹ • T (grad e) = h := by rw [hh, hv, map_smul]
  have hgradz : grad (g⁻¹ • Y) = δ • (v + p) := by
    rw [hp, hu, hv]
    simp only [map_smul, map_sub, smul_add, smul_sub, smul_smul, mul_inv_cancel₀ hδ,
      mul_inv_cancel_left₀ hδ, one_smul]
    abel
  have hzdef : g⁻¹ • Y = e + δ • u := by
    rw [hu, smul_smul, mul_inv_cancel₀ hδ, one_smul]; abel
  have heu : ⟪e, u⟫_ℂ = 0 := by
    rw [hu, inner_smul_right, inner_sub_right, inner_smul_right, hee, ← hg, inv_mul_cancel₀ hg0,
      sub_self, mul_zero]
  have hgradSv : gradS v = conj δ • e := by
    rw [hv, map_smul, heig, smul_smul, ← hδδ]
    congr 1
    field_simp
  have hvp : ⟪v, p⟫_ℂ = 0 := by
    rw [hp, ← inner_conj_symm, hadj, hgradSv, inner_smul_right, ← inner_conj_symm, heu]
    simp
  have hvv : ⟪v, v⟫_ℂ = 1 := by
    have : ⟪v, v⟫_ℂ = conj δ⁻¹ * ⟪grad e, v⟫_ℂ := by
      conv_lhs => rw [hv]
      rw [inner_smul_left, ← hv]
    rw [this, hadj, hgradSv, inner_smul_right, hee, mul_one, map_inv₀, inv_mul_cancel₀ hδc]
  have hvh' : ⟪v, h⟫_ℂ = 0 := by
    rw [hh, hv, map_smul, inner_smul_left, inner_smul_right, hvh, mul_zero, mul_zero]
  have hhv : ⟪h, v⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hvh', map_zero]
  have hTh : T h = -((a : ℂ) ^ 2) • v := by rw [hh, hT2]
  have hhh : ⟪h, h⟫_ℂ = (a : ℂ) ^ 2 := by
    conv_lhs => rw [hh]
    rw [hT, ← hh, hTh, inner_smul_right, hvv]; ring
  have hgradu_e : grad e = δ • v := by
    rw [hv, smul_smul, mul_inv_cancel₀ hδ, one_smul]
  -- the equation tested against an arbitrary vector
  have hproj : ∀ x : E, (w : ℂ) * (⟪x, e⟫_ℂ + δ * ⟪x, u⟫_ℂ) +
      δ * ⟪grad x, v + p - h - T p⟫_ℂ = g⁻¹ * ⟪x, e⟫_ℂ := by
    intro x
    have h1 : (w : ℂ) • (g⁻¹ • Y) + gradS (grad (g⁻¹ • Y) - T (grad (g⁻¹ • Y))) = g⁻¹ • e := by
      rw [← hY]
      simp only [map_smul, smul_add, ← smul_sub]
      rw [smul_comm]
    have h2 : ⟪x, (w : ℂ) • (g⁻¹ • Y) + gradS (grad (g⁻¹ • Y) - T (grad (g⁻¹ • Y)))⟫_ℂ
        = ⟪x, g⁻¹ • e⟫_ℂ := by rw [h1]
    rw [inner_add_right, inner_smul_right, ← hadj, hgradz, hzdef, inner_smul_right, map_smul,
      ← smul_sub, inner_smul_right, inner_add_right, inner_smul_right, map_add, ← hh] at h2
    rw [← h2]
    congr 2
    abel_nf
  -- tested against `e`
  have hE1 : (w : ℂ) + ((‖δ‖ ^ 2 : ℝ) : ℂ) * (1 + ⟪h, p⟫_ℂ) = g⁻¹ := by
    have := hproj e
    rw [hee, heu, hgradu_e, inner_smul_left, mul_zero, add_zero, mul_one, mul_one] at this
    rw [← this, ← hδδ]
    have e1 : ⟪v, v + p - h - T p⟫_ℂ = 1 + ⟪h, p⟫_ℂ := by
      rw [inner_sub_right, inner_sub_right, inner_add_right, hvv, hvp, hvh', hh, hT v p]
      ring
    rw [e1]; ring
  -- `M` is real
  set M : ℝ := (⟪h, p⟫_ℂ).re with hM
  have hMreal : ⟪h, p⟫_ℂ = (M : ℂ) := by
    have h1 : ⟪h, p⟫_ℂ = (g⁻¹ - w - ((‖δ‖ ^ 2 : ℝ) : ℂ)) / ((‖δ‖ ^ 2 : ℝ) : ℂ) := by
      have hne : ((‖δ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
      rw [← hE1]; field_simp; ring
    have h2 : (g⁻¹ - (w : ℂ) - ((‖δ‖ ^ 2 : ℝ) : ℂ)) / ((‖δ‖ ^ 2 : ℝ) : ℂ)
        = (((g.re)⁻¹ - w - ‖δ‖ ^ 2) / ‖δ‖ ^ 2 : ℝ) := by
      conv_lhs => rw [hgre]
      push_cast; ring
    have h3 : (⟪h, p⟫_ℂ).im = 0 := by rw [h1, h2]; exact Complex.ofReal_im _
    exact Complex.ext (by rw [Complex.ofReal_re]) (by rw [h3, Complex.ofReal_im])
  have hph : ⟪p, h⟫_ℂ = (M : ℂ) := by
    rw [← inner_conj_symm, hMreal, Complex.conj_ofReal]
  have hgval : g = ((1 / (w + ‖δ‖ ^ 2 * (1 + M)) : ℝ) : ℂ) := by
    rw [hMreal] at hE1
    have : g⁻¹ = ((w + ‖δ‖ ^ 2 * (1 + M) : ℝ) : ℂ) := by rw [← hE1]; push_cast; ring
    rw [← inv_inv g, this]; push_cast; rw [one_div]
  -- tested against `u`
  have hue : ⟪u, e⟫_ℂ = 0 := by rw [← inner_conj_symm, heu, map_zero]
  have hpv : ⟪p, v⟫_ℂ = 0 := by rw [← inner_conj_symm, hvp, map_zero]
  have hE2 : w * ‖u‖ ^ 2 + ‖p‖ ^ 2 = M := by
    have := hproj u
    rw [hue, mul_zero, zero_add, ← hp, inner_sub_right, inner_sub_right, inner_add_right, hpv,
      hph, inner_self_ofReal, inner_self_ofReal, zero_add] at this
    have h2 : δ * ((w : ℂ) * ((‖u‖ ^ 2 : ℝ) : ℂ) + ((‖p‖ ^ 2 : ℝ) : ℂ) - M - ⟪p, T p⟫_ℂ) = 0 := by
      rw [← this]; ring
    have h3 := (mul_eq_zero.1 h2).resolve_left hδ
    have h4 := congrArg Complex.re h3
    have h5 := re_inner_skew hT p
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at h4
    rw [h5] at h4
    linarith
  have hhnorm : ‖h‖ ^ 2 = a ^ 2 := by
    have := hhh
    rw [inner_self_ofReal] at this
    exact_mod_cast this
  have hD : a ^ 2 - M = ‖p - h‖ ^ 2 + w * ‖u‖ ^ 2 := by
    rw [@norm_sub_sq ℂ, hph, RCLike.re_to_complex, Complex.ofReal_re, hhnorm]
    linarith
  refine ⟨M, hgval, ?_, ?_, ?_⟩
  · rw [← hE2]; positivity
  · have : 0 ≤ ‖p - h‖ ^ 2 + w * ‖u‖ ^ 2 := by positivity
    linarith
  · intro f hf
    rw [hhdef]
    set ε : F := grad f - h with hε
    have hfe : ⟪f, e⟫_ℂ = 0 := by rw [← inner_conj_symm, hf, map_zero]
    have hfv : ⟪grad f, v⟫_ℂ = 0 := by
      rw [hadj, hgradSv, inner_smul_right, hfe, mul_zero]
    have hεv : ⟪ε, v⟫_ℂ = 0 := by rw [hε, inner_sub_left, hfv, hhv, sub_zero]
    have hgf : grad f = h + ε := by rw [hε]; abel
    have hE3 := hproj f
    rw [hfe, zero_add, mul_zero] at hE3
    have h1 : δ * ((w : ℂ) * ⟪f, u⟫_ℂ + ⟪grad f, v + p - h - T p⟫_ℂ) = 0 := by
      rw [← hE3]; ring
    have h2 := (mul_eq_zero.1 h1).resolve_left hδ
    have h3 : ⟪grad f, v + p - h - T p⟫_ℂ = (M : ℂ) - (a : ℂ) ^ 2 + ⟪ε + T ε, p - h⟫_ℂ := by
      have e1 : ⟪grad f, v + p - h - T p⟫_ℂ = ⟪grad f, p - h - T p⟫_ℂ := by
        have : v + p - h - T p = v + (p - h - T p) := by abel
        rw [this, inner_add_right, hfv, zero_add]
      have e2 : ⟪h, T p⟫_ℂ = 0 := by
        have := hT h p
        rw [hTh, inner_smul_left, hvp, mul_zero] at this
        have h' : ⟪h, T p⟫_ℂ = -0 := by rw [this]; simp
        simpa using h'
      have e3 : ⟪ε, T h⟫_ℂ = 0 := by
        rw [hTh, inner_smul_right, hεv, mul_zero]
      have e4 : ⟪T ε, p - h⟫_ℂ = -⟪ε, T p⟫_ℂ + ⟪ε, T h⟫_ℂ := by
        rw [hT, map_sub, inner_sub_right]; ring
      rw [e1, hgf, inner_add_left, inner_add_left, e4, e3]
      simp only [inner_sub_right, hMreal, hhh, e2]
      ring
    rw [h3] at h2
    have h4 : ((a ^ 2 - M : ℝ) : ℂ) = (w : ℂ) * ⟪f, u⟫_ℂ + ⟪ε + T ε, p - h⟫_ℂ := by
      push_cast
      linear_combination (-1 : ℂ) * h2
    have h5 := congrArg Complex.re h4
    simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
      sub_zero] at h5
    have h6 : (⟪f, u⟫_ℂ).re ≤ ‖f‖ * ‖u‖ := by simpa using re_inner_le_norm (𝕜 := ℂ) f u
    have h7 : (⟪ε + T ε, p - h⟫_ℂ).re ≤ ‖ε + T ε‖ * ‖p - h‖ := by simpa using re_inner_le_norm (𝕜 := ℂ) (ε + T ε) (p - h)
    have h8 : ‖ε + T ε‖ ^ 2 = (1 + a ^ 2) * ‖ε‖ ^ 2 := by
      have e1 : ‖T ε‖ ^ 2 = a ^ 2 * ‖ε‖ ^ 2 := by
        have : ⟪T ε, T ε⟫_ℂ = (a : ℂ) ^ 2 * ⟪ε, ε⟫_ℂ := by
          rw [hT, hT2, inner_smul_right]; ring
        rw [inner_self_ofReal, inner_self_ofReal] at this
        exact_mod_cast this
      rw [@norm_add_sq ℂ, RCLike.re_to_complex, re_inner_skew hT ε, e1]; ring
    have h9 : 0 ≤ (‖f‖ - ‖u‖) ^ 2 := sq_nonneg _
    have h10 : 0 ≤ (‖ε + T ε‖ - ‖p - h‖) ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h6 hw.le]

end Kpz.Noise
