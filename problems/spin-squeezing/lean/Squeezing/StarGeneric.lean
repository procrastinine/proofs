module

public import Squeezing.StarResonance

@[expose] public section

/-!
# Generic times and a zero of the linear response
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

def cubicLimit (a ρ g μ U : ℝ) := cubic a ρ g U * μ/8

def jumpLimit (ρ g U : ℝ) : ℂ := I * (g * Real.sqrt ρ:ℝ) * R₀ U

def detLimit (a ρ g μ U : ℝ) :=
  profile 0 (cubicLimit a ρ g μ U) 0 (jumpLimit ρ g U) 0

theorem detLimit_eq (a ρ g μ U : ℝ) :
    detLimit a ρ g μ U =
      6*(cubicLimit a ρ g μ U)^2 + (jumpLimit ρ g U).re^2 + (jumpLimit ρ g U).im^2 := by
  simp [detLimit,profile]

theorem third_div (hs : Scale w N μ) (hu : Tendsto u atTop (𝓝 U)) (a ρ g : ℝ) :
    Tendsto (fun k => third a ρ g (w k) (u k) (N k)/w k) atTop
      (𝓝 (cubicLimit a ρ g μ U)) := by
  apply (((((cubic_continuous a ρ g).tendsto U).comp hu).mul hs.ratio).div_const 8).congr'
  filter_upwards [hs.grows.eventually (eventually_gt_atTop 0)] with k hk
  simp only [third,Function.comp_apply]
  field_simp

theorem fifth_div (hs : Scale w N μ) (hu : Tendsto u atTop (𝓝 U)) (a ρ g : ℝ) :
    Tendsto (fun k => fifth a ρ g (w k) (u k) (N k)/w k) atTop (𝓝 0) :=
  (((((quintic_continuous a ρ g).tendsto U).comp hu).mul (hs.ratio.pow 2)).div_const 32).div_atTop
    hs.grows

theorem leading_div (hw : Tendsto w atTop atTop)
    (hu : Tendsto u atTop (𝓝 U)) (ρ g : ℝ) :
    Tendsto (fun k => leading ρ g (w k) (u k)/(w k:ℂ)) atTop (𝓝 (jumpLimit ρ g U)) := by
  apply (((R₀_continuous.tendsto U).comp hu).const_mul (I*(g*Real.sqrt ρ:ℝ))).congr'
  filter_upwards [hw.eventually (eventually_gt_atTop 0)] with k hk
  simp only [leading,Function.comp_apply]
  have hz := Complex.ofReal_ne_zero.mpr hk.ne'
  field_simp

theorem correction_div (hs : Scale w N μ) (hu : Tendsto u atTop (𝓝 U)) (a ρ g : ℝ) :
    Tendsto (fun k => correction a ρ g (w k) (u k) (N k)/(w k:ℂ)) atTop (𝓝 0) := by
  have hr := (R₀_continuous.tendsto U).comp hu
  have hj := (R₂_continuous.tendsto U).comp hu
  have hc := (((c_continuous a ρ g).tendsto U).comp hu).ofReal
  have hh := ((((hj.const_mul ((g:ℂ)^2)).sub (((hc.pow 2).mul hr).div_const 2)).const_mul
    (I*(g*Real.sqrt ρ:ℝ))).mul hs.ratio.ofReal).div_const 4
  have hf := hh.mul hs.grows.inv_tendsto_atTop.ofReal
  rw [Complex.ofReal_zero,mul_zero] at hf
  simpa only [Pi.inv_apply,correction,Complex.ofReal_inv,div_eq_mul_inv] using! hf

theorem generic_variance (hs : Scale w N μ) (hu : Tendsto u atTop (𝓝 U))
    (hσ : Detector σ a ρ g w u ε) :
    Tendsto (fun k => spinDet (σ k)/w k^2) atTop (𝓝 (detLimit a ρ g μ U)) :=
  Path.scaled_variance hσ hs.grows.inv_tendsto_atTop
    (third_div hs hu a ρ g) (fifth_div hs hu a ρ g) (leading_div hs.grows hu ρ g)
    (correction_div hs hu a ρ g)

theorem generic_cost (hs : Scale w N μ) (hu : Tendsto u atTop (𝓝 U))
    (hσ : Detector σ a ρ g w u ε) (hc : c a ρ g U ≠ 0) :
    Vanishing σ ∧ Tendsto (fun k => w k^2 * cost (σ k)) atTop
      (𝓝 (4 * detLimit a ρ g μ U / (c a ρ g U)^2)) := by
  have he := hs.grows.eventually (eventually_gt_atTop 0)
  have hm : Tendsto (fun k => w k^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hs.grows
  have hv : Tendsto (fun k => w k/w k^2) atTop (𝓝 0) := by
    apply hs.grows.inv_tendsto_atTop.congr'
    filter_upwards [he] with k hk
    rw [Pi.inv_apply]
    field_simp
  have hh := Path.resolved_cost hσ hm (by positivity)
    (linear_limit hs.grows hu a ρ g) (he.mono fun _ hk => hk.ne') hv
    hs.grows.inv_tendsto_atTop (third_div hs hu a ρ g) (fifth_div hs hu a ρ g)
    (leading_div hs.grows hu ρ g) (correction_div hs hu a ρ g)
  refine ⟨hh.1,?_⟩
  rw [show 4 * detLimit a ρ g μ U / (c a ρ g U)^2 =
    detLimit a ρ g μ U / (c a ρ g U/2)^2 by ring]
  apply hh.2.congr'
  filter_upwards [he] with k hk
  field_simp

end Squeezing.Star
