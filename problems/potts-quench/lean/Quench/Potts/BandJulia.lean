module

public import Quench.Potts.BandContraction

/-!
# How the endpoint derivative controls the full strip
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real

namespace Pick

open Complex (I)
variable {f : ℂ → ℂ} {d : ℝ} {z : ℂ}

def coordinate (z : ℂ) := Complex.exp (I * (π:ℂ) * (z-1/2))

theorem coordinate_norm (z : ℂ) : ‖coordinate z‖ = exp (-(π*z.im)) := by
  rw [coordinate,Complex.norm_exp]
  simp

theorem coordinate_re (z : ℂ) : (coordinate z).re = ‖coordinate z‖ * sin (π*z.re) := by
  have h : (I * (π:ℂ) * (z-1/2)).im = π*z.re - π/2 := by simp; ring
  rw [coordinate,Complex.norm_exp,Complex.exp_re,h,Real.cos_sub_pi_div_two]

theorem strip_sine_pos (hz : z ∈ strip) : 0 < sin (π*z.re) :=
  sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hz.1) (mul_lt_of_lt_one_right pi_pos hz.2)

theorem coordinate_right (hz : z ∈ strip) : coordinate z ∈ right := by
  change 0 < (coordinate z).re
  rw [coordinate_re, coordinate_norm]
  exact mul_pos (exp_pos _) (strip_sine_pos hz)

theorem chart_coordinate (hz : z ∈ strip) : chart (coordinate z) = z := by
  have h : (I * (π:ℂ) * (z-1/2)).im = π*z.re - π/2 := by simp; ring
  have h₁ : -π < (I * (π:ℂ) * (z-1/2)).im := by
    rw [h]
    linarith [mul_pos pi_pos hz.1, pi_pos]
  have h₂ : (I * (π:ℂ) * (z-1/2)).im ≤ π := by
    rw [h]
    linarith [mul_lt_of_lt_one_right pi_pos hz.2, pi_pos]
  rw [chart, coordinate, Complex.log_exp h₁ h₂,
    mul_div_cancel_left₀ _ (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero))]
  ring

theorem coordinate_control (z : ℂ) :
    (‖coordinate z‖+1)^2 ≤ 4 * exp (π*|z.im|) * ‖coordinate z‖ := by
  rw [coordinate_norm]
  have h₁ : exp (-(π*z.im)) ≤ exp (π*|z.im|) :=
    exp_le_exp.mpr (by rw [← mul_neg]; gcongr; exact neg_le_abs _)
  have h₂ : 1 ≤ exp (π*|z.im|) * exp (-(π*z.im)) := by
    rw [← exp_add,one_le_exp_iff,← sub_eq_add_neg]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (le_abs_self _) pi_pos.le)
  nlinarith [mul_le_mul_of_nonneg_right h₁ (exp_pos (-(π*z.im))).le,
    mul_le_mul_of_nonneg_right (one_le_exp_iff.mpr
      (by positivity : 0 ≤ π * |z.im|)) (exp_pos (-(π*z.im))).le]

theorem chart_differentiable : DifferentiableOn ℂ chart right :=
  fun _ h => (chart_diff (Or.inl h)).differentiableAt.differentiableWithinAt

theorem chart_deriv (he : HasDerivAt f (-(d:ℂ)) 0) :
    HasDerivAt (f ∘ chart) (-(↑(d/π) : ℂ)) (-I) := by
  have he' : HasDerivAt f (-(d:ℂ)) (chart (-I)) := by simpa
  convert he'.comp (-I) (chart_diff (by simp [Complex.slitPlane])) using 1
  push_cast
  field_simp
  rw [Complex.I_sq]
  ring

theorem strip_julia (hd : DifferentiableOn ℂ f strip) (hf : ∀ z ∈ strip, ‖f z‖ ≤ 1)
    (h₀ : f 0 = 1) (he : HasDerivAt f (-(d:ℂ)) 0) (hp : 0 ≤ d) (hz : z ∈ strip) :
    ‖1 - f z‖ ≤ (4*d/π) * exp (π*|z.im|) / sin (π*z.re) := by
  have h := julia (hd.comp chart_differentiable chart_maps) (fun _ h => hf _ (chart_maps h))
    (by simp [h₀]) (chart_deriv he) (coordinate_right hz)
  rw [Function.comp_apply, chart_coordinate hz, coordinate_re] at h
  have hx : 0 < ‖coordinate z‖ := by rw [coordinate_norm]; positivity
  have hs := strip_sine_pos hz
  by_cases hm : 1 - f z = 0
  · rw [hm,norm_zero]
    positivity
  have hq : 1 - ‖f z‖^2 ≤ 2 * ‖1 - f z‖ := by
    have ht := norm_sub_norm_le (1:ℂ) (f z)
    rw [norm_one] at ht
    nlinarith [sq_nonneg (1-‖f z‖)]
  have h₁ : ‖coordinate z+I‖^2 ≤ 4 * exp (π*|z.im|) * ‖coordinate z‖ :=
    le_trans (pow_le_pow_left₀ (norm_nonneg _)
      (by simpa using norm_add_le (coordinate z) I) 2) (coordinate_control _)
  have h₂ := h.trans (mul_le_mul h₁
    (mul_le_mul_of_nonneg_left hq (by positivity)) (mul_nonneg (by positivity)
      (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) (hf z hz)))) (by positivity))
  rw [le_div_iff₀ hs]
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) hx)
    (norm_pos_iff.mpr hm))
  convert h₂ using 1 <;> ring

end Pick

namespace RowLine

variable {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {l : ℝ}
  (L : RowLine C (finRotate n)) (P : Bulk l) {z : ℂ}

theorem deficit_nonneg (hn : 0 < n) (hq : q C = (2*cos l)^2)
    (hl : 0 ≤ l) (hl' : l < π/2) : 0 ≤ L.deficit P := by
  have h := L.endpoint_distance P hn hq hl hl'
  linarith [show 0 ≤ π * ‖1 - L.value ((shift (finRotate n).symm).map Complex.ofReal)‖
    by positivity]

theorem reduced_julia (hn : 0 < n) (hq : q C = (2*cos l)^2)
    (hl : 0 ≤ l) (hl' : l < π/2) (hz : z ∈ Pick.strip) :
    ‖1 - L.reduced P z‖ ≤ (4*L.deficit P/π) * exp (π*|z.im|) / sin (π*z.re) :=
  Pick.strip_julia
    (fun _ h => (L.reduced_diff P hn (band_of_open h)).differentiableWithinAt)
    (fun _ h => L.reduced_contracts P hn hq hl hl' (band_of_open h))
    (L.reduced_zero P hl hl') (L.reduced_deriv P hn hl hl')
    (L.deficit_nonneg P hn hq hl hl') hz

end RowLine

end Quench.Potts
end
