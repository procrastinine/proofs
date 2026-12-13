module

public import Squeezing.MixedAngles
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

@[expose] public section

/-!
# Spin covariance through the square-root time scale

For a twisting phase $s/N$, the only parameter needed for the
macroscopic covariance is the limit of $s/\sqrt N$. We allow either
sign, a varying sequence of sizes and any fixed initial polarization.
At zero scaled time, cancellation in the determinant calls for a
finer estimate.
-/

noncomputable section
namespace Squeezing.Mixed.Diffusive

open Filter OAT CubicTime
open scoped Topology

variable {n : ℕ → ℕ} {s : ℕ → ℝ} {K : ℝ}

theorem sine (x : ℝ) : Real.sin x = x*Real.sinc x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Real.sinc_of_ne_zero hx,mul_div_cancel₀ _ hx]

theorem inverse_particles_limit (hn : Tendsto n atTop atTop) :
    Tendsto (fun k => 1 / particles (n k)) atTop (𝓝 0) := by
  have h := (inverse_limit.comp hn).pow 3
  simp only [Function.comp_apply,inv_pow,scale_cube,zero_pow (by decide : 3 ≠ 0)] at h
  simpa only [one_div] using! h

theorem proportion (hn : Tendsto n atTop atTop) (c : ℝ) :
    Tendsto (fun k => ((n k:ℝ)+c) / particles (n k)) atTop (𝓝 1) := by
  apply ((fraction_limit c).comp hn).congr'
  filter_upwards with k
  rw [Function.comp_apply,fraction,scale_cube]

theorem phase (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun k => s k / Real.sqrt (particles (n k))) atTop (𝓝 K)) :
    Tendsto (fun k => s k / particles (n k)) atTop (𝓝 0) := by
  have h := ht.mul (inverse_particles_limit hn).sqrt
  rw [Real.sqrt_zero,mul_zero] at h
  apply h.congr'
  filter_upwards with k
  rw [Real.sqrt_div zero_le_one,Real.sqrt_one,div_mul_div_comm,←sq,
    Real.sq_sqrt (size_pos _).le,mul_one]

theorem sinc_limit (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun k => s k / Real.sqrt (particles (n k))) atTop (𝓝 K)) (a : ℝ) :
    Tendsto (fun k => Real.sinc (a*(s k/particles (n k)))) atTop (𝓝 1) := by
  have h := Real.continuous_sinc.continuousAt.tendsto.comp ((phase hn ht).const_mul a)
  simpa only [mul_zero,Real.sinc_zero,Function.comp_apply] using! h

theorem cos_difference (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun k => s k / Real.sqrt (particles (n k))) atTop (𝓝 K)) (a : ℝ) :
    Tendsto (fun k => (n k:ℝ) * (Real.cos (a*(s k/particles (n k))) - 1))
      atTop (𝓝 (-(a*K)^2/2)) := by
  have h := ((proportion hn 0).mul (((ht.const_mul a).mul (sinc_limit hn ht (a/2))).pow 2))
  have hh := h.neg.div_const 2
  rw [mul_one,one_mul] at hh
  apply hh.congr'
  filter_upwards with k
  rw [show a*(s k/particles (n k)) = 2*(a/2*(s k/particles (n k))) by ring,
    Real.cos_two_mul',Real.cos_sq',sine,add_zero]
  have hp := size_pos (n k)
  rw [mul_pow (a*_ : ℝ),mul_pow a,div_pow (s k) (Real.sqrt _),Real.sq_sqrt hp.le]
  field_simp
  ring

theorem cosine (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun k => s k / Real.sqrt (particles (n k))) atTop (𝓝 K)) (a : ℝ) :
    Tendsto (fun k => Real.cos (a*(s k/particles (n k)))^(n k))
      atTop (𝓝 (Real.exp (-(a*K)^2/2))) := by
  let f := fun k => Real.cos (a*(s k/particles (n k)))
  have hf : Tendsto f atTop (𝓝 1) := by
    simpa only [f,Function.comp_apply,mul_zero,Real.cos_zero] using!
      Real.continuous_cos.continuousAt.tendsto.comp ((phase hn ht).const_mul a)
  have hp := hf.eventually (eventually_gt_nhds zero_lt_one)
  have hu := cos_difference hn ht a
  have hl := hu.div hf one_ne_zero
  rw [div_one] at hl
  have hh : Tendsto (fun k => (n k:ℝ)*Real.log (f k)) atTop (𝓝 (-(a*K)^2/2)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    · filter_upwards [hp] with k hk
      change (n k:ℝ)*(f k-1)/f k ≤ _
      rw [mul_div_assoc,sub_div,div_self hk.ne',one_div]
      exact mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hk) (Nat.cast_nonneg _)
    filter_upwards [hp] with k hk
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hk) (Nat.cast_nonneg _)
  apply hh.rexp.congr'
  filter_upwards [hp] with k hk
  rw [Real.exp_nat_mul,Real.exp_log hk]

theorem polarization_limit (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun k => s k / Real.sqrt (particles (n k))) atTop (𝓝 K)) (p : ℝ) :
    Tendsto (fun k => polarization (n k) p (s k/particles (n k)))
      atTop (𝓝 (p*Real.exp (-K^2/2))) := by
  have h := (cosine hn ht 1).mul (Real.continuous_cos.continuousAt.tendsto.comp (phase hn ht))
  simpa only [Function.comp_apply,one_mul,Real.cos_zero,mul_one,polarization,pow_succ] using!
    h.const_mul p

theorem shear_limit (hn : Tendsto n atTop atTop) (hs : ∀ᶠ k in atTop, s k ≠ 0)
    (ht : Tendsto (fun k => s k / Real.sqrt (particles (n k))) atTop (𝓝 K)) (p : ℝ) :
    Tendsto (fun k => shear (n k) p (s k/particles (n k)) / s k)
      atTop (𝓝 (p*Real.exp (-K^2/2))) := by
  have h := (((proportion hn 1).mul_const p).mul (sinc_limit hn ht 1)).mul (cosine hn ht 1)
  simp only [one_mul,mul_one] at h
  apply h.congr'
  filter_upwards [hs] with k hk
  rw [shear,sine]
  have := size_pos (n k)
  field_simp

theorem diagonal_limit (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun k => s k / Real.sqrt (particles (n k))) atTop (𝓝 K)) (p : ℝ) :
    Tendsto (fun k => (1+excess (n k) p (s k/particles (n k))) / particles (n k))
      atTop (𝓝 (p^2*(1-Real.exp (-2*K^2))/2)) := by
  have hh := (inverse_particles_limit hn).add (((proportion hn 1).mul_const (p^2)).mul
    (((cosine hn ht 2).const_sub 1).div_const 2))
  rw [show -(2*K)^2/2 = -2*K^2 by ring,zero_add,one_mul,←mul_div_assoc] at hh
  apply hh.congr'
  filter_upwards with k
  rw [excess]
  ring

theorem determinant_limit (hn : Tendsto n atTop atTop) (hs : ∀ᶠ k in atTop, s k ≠ 0)
    (ht : Tendsto (fun k => s k / Real.sqrt (particles (n k))) atTop (𝓝 K)) (p : ℝ) :
    Tendsto (fun k => determinant (n k) p (s k/particles (n k)) / particles (n k))
      atTop (𝓝 (p^2*(1-Real.exp (-2*K^2))/2 - (p*Real.exp (-K^2/2)*K)^2)) := by
  have hh := (diagonal_limit hn ht p).sub (((shear_limit hn hs ht p).mul ht).pow 2)
  apply hh.congr'
  filter_upwards [hs] with k hk
  rw [div_mul_div_cancel₀ hk,div_pow,Real.sq_sqrt (size_pos _).le,determinant,sub_div]

theorem finite (hn : Tendsto n atTop atTop) (hs : ∀ᶠ k in atTop, s k ≠ 0)
    (ht : Tendsto (fun k => s k / Real.sqrt (particles (n k))) atTop (𝓝 K)) (p : ℝ) :
    Tendsto (fun k => polarization (n k) p (s k/particles (n k)))
      atTop (𝓝 (p*Real.exp (-K^2/2))) ∧
    Tendsto (fun k => shear (n k) p (s k/particles (n k)) / s k)
      atTop (𝓝 (p*Real.exp (-K^2/2))) ∧
    Tendsto (fun k => (1+excess (n k) p (s k/particles (n k))) / particles (n k))
      atTop (𝓝 (p^2*(1-Real.exp (-2*K^2))/2)) ∧
    Tendsto (fun k => determinant (n k) p (s k/particles (n k)) / particles (n k))
      atTop (𝓝 (p^2*(1-Real.exp (-2*K^2))/2 - (p*Real.exp (-K^2/2)*K)^2)) :=
  ⟨polarization_limit hn ht p,shear_limit hn hs ht p,diagonal_limit hn ht p,
    determinant_limit hn hs ht p⟩

end Squeezing.Mixed.Diffusive
