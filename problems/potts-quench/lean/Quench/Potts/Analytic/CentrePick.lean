module

public import Quench.Potts.BandJulia

/-!
# Controlling a strip contraction by its modulus at the centre
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Pick

open Real
open scoped ComplexConjugate

variable {f : ℂ → ℂ} {z : ℂ}

theorem centre_mem : (1/2:ℂ) ∈ strip := by norm_num [strip]

theorem chart_centre : chart 1 = 1/2 := by simp [chart]

theorem centre_pick (hd : DifferentiableOn ℂ f strip) (hf : ∀ z ∈ strip, ‖f z‖ ≤ 1)
    (hz : z ∈ strip) :
    ‖1 - conj (f (1/2)) * f z‖ ≤
      (2*(1-‖f (1/2)‖^2)) * exp (π*|z.im|) / sin (π*z.re) := by
  have h := pick (hd.comp chart_differentiable chart_maps) (fun _ h => hf _ (chart_maps h))
    (show (1:ℂ) ∈ right by simp [right]) (coordinate_right hz)
  rw [Function.comp_apply,Function.comp_apply,chart_centre,chart_coordinate hz,
    Complex.one_re,mul_one,map_one,coordinate_re] at h
  have hx : 0 < ‖coordinate z‖ := by rw [coordinate_norm]; positivity
  have hs := strip_sine_pos hz
  have hp := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) (hf _ centre_mem) (n := 2))
  by_cases hm : 1 - conj (f (1/2)) * f z = 0
  · rw [hm,norm_zero];positivity
  have hq : 1 - ‖f z‖^2 ≤ 2 * ‖1 - conj (f (1/2)) * f z‖ := by
    have ht := norm_sub_norm_le (1:ℂ) (conj (f (1/2)) * f z)
    rw [norm_one,norm_mul,Complex.norm_conj] at ht
    nlinarith [sq_nonneg (1-‖f z‖),
      mul_le_of_le_one_left (norm_nonneg (f z)) (hf _ centre_mem)]
  have h₁ : ‖coordinate z+1‖^2 ≤ 4 * exp (π*|z.im|) * ‖coordinate z‖ :=
    le_trans (pow_le_pow_left₀ (norm_nonneg _)
      (by simpa using norm_add_le (coordinate z) 1) 2) (coordinate_control _)
  have h₂ := h.trans (mul_le_mul h₁
    (mul_le_mul_of_nonneg_left hq hp) (mul_nonneg hp
      (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) (hf z hz)))) (by positivity))
  rw [le_div_iff₀ hs]
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) hx)
    (norm_pos_iff.mpr hm))
  convert h₂ using 1 <;> ring

theorem distance_le {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖b - a‖ ≤ ‖1 - conj a * b‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h := mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) ha (n := 2)))
    (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hb (n := 2)))
  simp [Complex.sq_norm, Complex.normSq_apply] at h ⊢
  linarith

theorem pair_distance {a b c : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    ‖1 - b * star c‖ ≤ ‖1 - star a * b‖ + ‖1 - star a * c‖ := by
  rw [show 1-b*star c = (1-star a*b) - b*star (c-a) by rw [star_sub];ring]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul,norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans (distance_le ha hc)

theorem pair_centre (hd : DifferentiableOn ℂ f strip) (hf : ∀ z ∈ strip, ‖f z‖ ≤ 1)
    (hz : z ∈ strip) :
    ‖1 - f z * star (f (reflect z))‖ ≤
      4*(1-‖f (1/2)‖^2) * exp (π*|z.im|) / sin (π*z.re) := by
  have hm : reflect z ∈ strip := by
    obtain ⟨ha,hb⟩ := hz
    simp [reflect,strip,ha,hb]
  refine (pair_distance (hf _ centre_mem) (hf z hz) (hf _ hm)).trans
    ((add_le_add (centre_pick hd hf hz) (centre_pick hd hf hm)).trans_eq ?_)
  rw [show (reflect z).im = z.im by simp [reflect],
    show π*(reflect z).re = π-π*z.re by simp [reflect];ring,Real.sin_pi_sub]
  ring

end Quench.Potts.Pick
end
