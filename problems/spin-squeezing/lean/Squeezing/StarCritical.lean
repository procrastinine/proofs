module

public import Squeezing.StarGeneric

@[expose] public section

/-!
# Residual noise at a vanishing linear response
-/

noncomputable section
namespace Squeezing.Star
open Filter
open scoped Topology

open ChainOperators Exchange SpinBath Mixed MixedNoise PairNoise
open scoped InnerProductSpace
open ExchangeStar
open Complex (I)
variable {N : ℕ → ℕ} {σ : ∀ k, Op (N k)} {w u ε : ℕ → ℝ}
variable {a ρ g μ h U : ℝ}

/-- The linear response is only of order √m. Cubic shear then
has an order-one effect on the attainable Wineland cost. -/
theorem weak_response {b : ℝ} (hs : Scale w N μ) (hu : Tendsto u atTop (𝓝 U))
    (hσ : Detector σ a ρ g w u ε)
    (hb : Tendsto (fun k => linear a ρ g (w k) (u k)/w k) atTop (𝓝 b))
    (hd : 0 < detLimit a ρ g μ U) :
    Tendsto (fun k => cost (σ k)) atTop
      (𝓝 (detLimit a ρ g μ U /
        (detLimit a ρ g μ U + (b + 3*cubicLimit a ρ g μ U)^2))) := by
  have hm : Tendsto (fun k => w k^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hs.grows
  have hx : Tendsto (fun k => cross (σ k)/Real.sqrt (w k^2)) atTop
      (𝓝 (b + 3*cubicLimit a ρ g μ U)) := by
    have hh := Path.scaled_cross hσ hs.grows hb (third_div hs hu a ρ g) (fifth_div hs hu a ρ g)
    rw [mul_zero,add_zero] at hh
    apply hh.congr'
    filter_upwards [hs.grows.eventually (eventually_gt_atTop 0)] with k hk
    rw [Real.sqrt_sq hk.le]
  have hv := generic_variance hs hu hσ
  have hy := add_regression (Eventually.of_forall fun _ => sq_nonneg _) hv hx
  simpa only [one_pow,one_mul] using cost_from_moments one_ne_zero (by positivity)
    (Path.centered hσ) hm (Path.contrast hσ) hy hv

/-- Exactly at the first return a purely cubic response to a Gaussian
charge has squared correlation 3/5. -/
theorem cancellation (hs : Scale w N μ) (hρ : 0 < ρ) (hg : 0 < g)
    (hσ : Detector σ a ρ g w (fun _ => 1) ε) (hz : c a ρ g 1 = 0) :
    Tendsto (fun k => cost (σ k)) atTop (𝓝 (2/5)) := by
  have hh : Tendsto (fun k => linear a ρ g (w k) 1/w k) atTop (𝓝 0) := by
    simpa only [linear,hz,mul_zero,zero_add] using
      (tendsto_const_nhds (x:=ρ*g^2*B₁ 1/2)).div_atTop hs.grows
  have hc : 0 < cubicLimit a ρ g μ 1 := by
    have hw := omega_pos
    have hm := hs.positive
    rw [cubicLimit,cubic,hz,d_one]
    norm_num
    positivity
  have hd : detLimit a ρ g μ 1 = 6*cubicLimit a ρ g μ 1^2 := by
    simp [detLimit_eq,jumpLimit,R₀_one]
  have hp : 0 < detLimit a ρ g μ 1 := by rw [hd]; positivity
  have ht := weak_response hs tendsto_const_nhds hσ hh hp
  rw [hd,zero_add] at ht
  convert ht using 2
  field_simp
  ring

theorem at_zero_slope (hs : Scale w N μ)
    (hσ : Detector σ a ρ g w (fun _ => U) ε)
    (hc : c a ρ g U = 0) (hd : 0 < detLimit a ρ g μ U) :
    Tendsto (fun k => cost (σ k)) atTop
      (𝓝 (detLimit a ρ g μ U /
        (detLimit a ρ g μ U + (3*cubicLimit a ρ g μ U)^2))) := by
  have hh : Tendsto (fun k => linear a ρ g (w k) U/w k) atTop (𝓝 0) := by
    simpa only [linear,hc,mul_zero,zero_add] using
      (tendsto_const_nhds (x:=ρ*g^2*B₁ U/2)).div_atTop hs.grows
  simpa only [zero_add] using weak_response hs tendsto_const_nhds hσ hh hd

end Squeezing.Star
