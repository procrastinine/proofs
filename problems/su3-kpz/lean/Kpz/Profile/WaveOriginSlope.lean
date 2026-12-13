import Kpz.Profile.WaveSutherland

/-!
# Differentiating a transported charge at zero rapidity

It suffices to know the overlap with the initial charge and with the
current on its preceding bond. The two overlaps exhaust the norm
through quadratic order, so their first derivatives determine the
derivative as a Hilbert vector.
-/

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace Kpz.Profile.Cut.Origin

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {χ u : ℝ} {x j b : H}

lemma quadratic_error (hx : ‖x‖^2 = χ) (hj : ‖j‖^2 = 2*χ)
    (ho : ⟪x,j⟫_ℂ = 0) (hb : ‖b‖^2 ≤ χ)
    (h₀ : ⟪x,b⟫_ℂ = ((χ * (1/(u^2+1)):ℝ):ℂ))
    (h₁ : ⟪j,b⟫_ℂ = ((χ * (2*u/(u^2+1)^2):ℝ):ℂ)) :
    ‖b - x - u • j‖^2 ≤ 6*χ*u^4 := by
  have hc : 0 ≤ χ := hx ▸ sq_nonneg _
  have hw : 0 < u^2+1 := by positivity
  have h : χ + (u^2)*(2*χ) - 2*(χ*(1/(u^2+1)) + u*(χ*(2*u/(u^2+1)^2))) + χ ≤
      6*χ*u^4 := by
    field_simp
    nlinarith only [show 0 ≤ 10*χ*u^6 + 6*χ*u^8 by positivity]
  rw [sub_sub,norm_sub_rev,RCLike.real_smul_eq_coe_smul (K := ℂ),
    norm_sub_sq (𝕜 := ℂ),norm_add_sq (𝕜 := ℂ),inner_add_left,inner_smul_left,inner_smul_right,
    ho,h₀,h₁,norm_smul,mul_pow,RCLike.norm_ofReal,sq_abs,hx,hj]
  simp only [RCLike.conj_ofReal,mul_zero,map_zero,add_zero]
  change χ + u^2*(2*χ) - 2*((((χ*(1/(u^2+1)):ℝ):ℂ) +
    (u:ℂ)*((χ*(2*u/(u^2+1)^2):ℝ):ℂ)).re) + ‖b‖^2 ≤ _
  rw [← Complex.ofReal_mul,← Complex.ofReal_add,Complex.ofReal_re]
  linarith

lemma hasDerivAt_of_quadratic {f : ℝ → H} (hχ : 0 ≤ χ)
    (h : ∀ u : ℝ, ‖f u - x - u • j‖^2 ≤ 6*χ*u^4) :
    f 0 = x ∧ HasDerivAt f j 0 := by
  have he : f 0 = x := by
    have h₀ := h 0
    rw [zero_smul,sub_zero,zero_pow (by decide : 4 ≠ 0),mul_zero] at h₀
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (f 0-x)]))
  refine ⟨he,hasDerivAt_iff_tendsto.mpr ?_⟩
  simp only [he,sub_zero,Real.norm_eq_abs]
  have ht : Tendsto (fun u : ℝ => Real.sqrt (6*χ)*|u|) (𝓝 0) (𝓝 0) := by
    simpa only [abs_zero,mul_zero] using
      (show Continuous (fun u : ℝ => Real.sqrt (6*χ)*|u|) by fun_prop).tendsto 0
  refine squeeze_zero (fun _ => by positivity) ?_ ht
  intro u
  by_cases hu : u = 0
  · simp [hu]
  have hu' : 0 < |u| := abs_pos.mpr hu
  rw [inv_mul_le_iff₀ hu']
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 6*χ),sq_abs]
  exact (h u).trans_eq (by ring)

end Kpz.Profile.Cut.Origin
