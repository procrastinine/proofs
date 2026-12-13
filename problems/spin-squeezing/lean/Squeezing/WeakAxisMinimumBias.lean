module

public import Squeezing.WeakAxisMinimumAxis

@[expose] public section

/-!
# The finite shift of the ideal fitted slope

At cube root shear the cosine power differs from one by an amount
that matters on the readout axis. After multiplication by the shear
its leading correction is half the cube of the limiting scaled time.
-/

noncomputable section
namespace Squeezing.WeakAxis
namespace Minimum
open ChainOperators Conjecture Mixed MixedNoise OAT CubicTime PairNoise
  GraphCost Parity GraphSpin.Angle
open Velocity (translate translate_sub translate_smul)
open Filter
open scoped Topology InnerProductSpace

variable {n : ℕ → ℕ} {H : ∀ k, Op (n k+2)} {a δ t z : ℕ → ℝ}
  {κ c b : ℝ}


variable {s x : ℝ}

theorem power_difference (hx : 0 ≤ x) (hu : x ≤ 1) (m : ℕ) :
    m*(1-x)*x^m ≤ 1-x^m ∧ 1-x^m ≤ m*(1-x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h₀ := pow_nonneg hx m
    have h₁ := pow_le_one₀ hx hu (n:=m)
    have hh := mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg (m+1)) (sub_nonneg.mpr hu)) h₀) hu
    rw [Nat.cast_succ,pow_succ]
    rw [Nat.cast_succ] at hh
    constructor
    · rw [←mul_assoc]
      refine hh.trans ?_
      linear_combination ih.1
    linear_combination ih.2 + mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hu)

theorem weighted_cosine (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun k => z k/scale (n k)) atTop (𝓝 κ)) :
    Tendsto (fun k => z k*((n k:ℝ)*(1-Real.cos (z k/particles (n k)))))
      atTop (𝓝 (κ^3/2)) := by
  have hp := ((ht.pow 3).mul (Diffusive.proportion hn 0)).mul
    ((Diffusive.sinc_limit hn (cubic_early hn ht) (1/2)).pow 2) |>.div_const 2
  rw [one_pow,mul_one,mul_one] at hp
  apply hp.congr'
  filter_upwards with k
  have hm := size_pos (n k)
  have he := Real.cos_two_mul' (1/2*(z k/particles (n k)))
  rw [show 2*(1/2*(z k/particles (n k)))=z k/particles (n k) by ring,
    Real.cos_sq',Diffusive.sine] at he
  rw [he,div_pow,scale_cube,add_zero]
  field_simp
  ring

theorem weighted_power (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun k => z k/scale (n k)) atTop (𝓝 κ))
    (hs : ∀ᶠ k in atTop, 0 ≤ z k) :
    Tendsto (fun k => z k*(1-Real.cos (z k/particles (n k))^(n k))) atTop (𝓝 (κ^3/2)) := by
  have hm := cubic_early hn ht
  have hc := Diffusive.cosine hn hm 1
  norm_num at hc
  have h₀ := Real.continuous_cos.continuousAt.tendsto.comp (Diffusive.phase hn hm)
  rw [Real.cos_zero] at h₀
  have hl := weighted_cosine hn ht
  have hu := hl.mul hc
  rw [mul_one] at hu
  have hh := (h₀.eventually_const_le zero_lt_one).mono
    fun k hk => power_difference hk (Real.cos_le_one _) (n k)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hu hl
  · filter_upwards [hh,hs] with k hk hz
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hk.1 hz
  filter_upwards [hh,hs] with k hk hz
  exact mul_le_mul_of_nonneg_left hk.2 hz

theorem sine_bias (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun k => z k/scale (n k)) atTop (𝓝 κ))
    (hs : ∀ᶠ k in atTop, 0 ≤ z k) :
    Tendsto (fun k => z k-((n k:ℝ)+1)*Real.sin (z k/particles (n k))) atTop (𝓝 0) := by
  have hm := Real.continuous_sin.continuousAt.tendsto.comp
    (Diffusive.phase hn (cubic_early hn ht))
  rw [Real.sin_zero] at hm
  have hu := ((ht.pow 3).div_atTop (particles_top hn)).div_const 6
  rw [zero_div] at hu
  have hb : Tendsto (fun k => z k-particles (n k)*Real.sin (z k/particles (n k))) atTop
      (𝓝 0) := by
    apply squeeze_zero' _ _ hu
    · filter_upwards [hs] with k hk
      have hp := size_pos (n k)
      rw [sub_nonneg,←le_div_iff₀' hp]
      exact Real.sin_le (div_nonneg hk hp.le)
    filter_upwards [hs] with k hk
    have hp := size_pos (n k)
    have he := Real.sin_ge_sub_cube (div_nonneg hk hp.le)
    rw [div_pow,scale_cube]
    field_simp at he ⊢
    linarith only [he]
  have hl := hb.add hm
  rw [add_zero] at hl
  apply hl.congr'
  filter_upwards with k
  rw [Function.comp_apply,particles]
  ring

theorem reference_bias (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun k => z k/scale (n k)) atTop (𝓝 κ))
    (hs : ∀ᶠ k in atTop, 0 ≤ z k) :
    Tendsto (fun k => z k-referenceCross (n k) (z k)) atTop (𝓝 (κ^3/2)) := by
  have hc := Diffusive.cosine hn (cubic_early hn ht) 1
  norm_num at hc
  have hh := (weighted_power hn ht hs).add ((sine_bias hn ht hs).mul hc)
  rw [zero_mul,add_zero] at hh
  apply hh.congr'
  filter_upwards with k
  rw [referenceCross,Mixed.shear]
  ring


namespace Protocol
variable (p : Protocol n H a δ)
include p

omit p in
theorem cubic_shear (hx : 0 < κ)
    (ht : Tendsto (fun k => (a k*t k/2)/scale (n k)) atTop (𝓝 κ)) :
    ∀ᶠ k in atTop, 0 ≤ a k*t k/2 := by
  filter_upwards [ht.eventually_const_lt hx] with k hk
  simpa only [zero_mul] using ((lt_div_iff₀ (scale_positive _)).mp hk).le

theorem cubic_error
    (ht : Tendsto (fun k => (a k*t k/2)/scale (n k)) atTop (𝓝 κ)) :
    Tendsto (fun k => tolerance (n k) (a k*t k/2) (δ k)) atTop (𝓝 0) := by
  have hh := (p.error.const_mul 2).mul (ht.const_add 1)
  rw [mul_zero,zero_mul] at hh
  exact hh

theorem bias (hx : 0 < κ)
    (ht : Tendsto (fun k => (a k*t k/2)/scale (n k)) atTop (𝓝 κ)) :
    Tendsto (fun k => a k*t k/2-cross (quench (H k) (t k))) atTop (𝓝 (κ^3/2)) := by
  have hs := cubic_shear hx ht
  apply close_limit (reference_bias p.size ht hs) (p.cubic_error ht)
  filter_upwards [p.sample (p.positive_time hs)] with k hk
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact hk.compare.shear

theorem cubic_det (hx : 0 < κ)
    (ht : Tendsto (fun k => (a k*t k/2)/scale (n k)) atTop (𝓝 κ)) :
    Tendsto (fun k => spinDet (quench (H k) (t k))) atTop (𝓝 (1+κ^6/6)) := by
  have hr := p.sample (p.positive_time (cubic_shear hx ht))
  have hs : Tendsto (fun k => Real.sqrt (spinDet (quench (H k) (t k)))) atTop
      (𝓝 (Real.sqrt (1+κ^6/6))) := by
    apply close_limit (ideal_cubic p.size ht).sqrt (p.cubic_error ht)
    filter_upwards [hr] with k hk
    simpa only [add_zero] using hk.compare.residual
  have hu := hs.pow 2
  rw [Real.sq_sqrt (by positivity)] at hu
  exact hu.congr' (hr.mono fun _ hk => Real.sq_sqrt hk.compare.centered.det_nonnegative)

end Protocol

end Minimum
end Squeezing.WeakAxis
