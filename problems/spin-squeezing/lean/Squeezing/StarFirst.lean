module

public import Squeezing.StarWindow

@[expose] public section

/-!
# The two noise terms in the first return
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

def sensitivity (a ρ g μ : ℝ) := a*(c a ρ g 1)^2*μ/16
def angleError (a ρ g μ : ℝ) := (-60*ρ*g^6/Ω^5 - 3*(c a ρ g 1)^5/40) * μ^2/32
def leaked (ρ g μ : ℝ) := 3*g^3*Real.sqrt ρ*μ/(2*Ω^2)

theorem tuned_quintic (ht : Tune a ρ g) :
    quintic a ρ g 1 = -60*ρ*g^6/Ω^5 - 3*(c a ρ g 1)^5/40 := by
  have hd : d a ρ g 1 = c a ρ g 1^3/6 := sub_eq_zero.mp ht
  rw [quintic,e_one,hd]
  ring

theorem tuned_positive (ht : Tune a ρ g) (hρ : 0 < ρ) (hg : 0 < g) :
    0 < c a ρ g 1 := by
  have hw := omega_pos
  have hd : 0 < d a ρ g 1 := by rw [d_one]; positivity
  have he : d a ρ g 1 = c a ρ g 1^3/6 := sub_eq_zero.mp ht
  by_contra! h
  have hh := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (c a ρ g 1))
  linarith only [hd,he,hh]

theorem third_limit (hs : Scale w N μ) (ht : Tune a ρ g)
    (hu : Tendsto (fun k => w k*(u k-1)) atTop (𝓝 h)) :
    Tendsto (fun k => third a ρ g (w k) (u k) (N k)) atTop
      (𝓝 (-sensitivity a ρ g μ*h)) := by
  have hr := rescale (ExchangeStar.derivative a ρ g) ht (near_return hs.grows hu) hu
  have hh := (hr.mul hs.ratio).div_const 8
  simp only [smul_eq_mul] at hh
  convert hh using 2
  · rfl
  unfold sensitivity
  ring

theorem fifth_limit (hs : Scale w N μ) (ht : Tune a ρ g)
    (hu : Tendsto u atTop (𝓝 1)) :
    Tendsto (fun k => fifth a ρ g (w k) (u k) (N k)) atTop
      (𝓝 (angleError a ρ g μ)) := by
  have hh := ((((quintic_continuous a ρ g).tendsto 1).comp hu).mul (hs.ratio.pow 2)).div_const 32
  rw [tuned_quintic ht] at hh
  exact hh

theorem leading_limit (hw : Tendsto w atTop atTop)
    (hu : Tendsto (fun k => w k*(u k-1)) atTop (𝓝 h)) (ρ g : ℝ) :
    Tendsto (fun k => leading ρ g (w k) (u k)) atTop
      (𝓝 ((g * Real.sqrt ρ * h : ℝ):ℂ)) := by
  have hr := rescale R₀_derivative_one R₀_one (near_return hw hu) hu
  simp only [Complex.real_smul] at hr
  have hh := hr.const_mul (I * (g * Real.sqrt ρ:ℝ))
  convert hh using 2
  · rfl
  push_cast
  ring_nf
  simp [Complex.I_sq]

theorem correction_limit (hs : Scale w N μ) (hu : Tendsto u atTop (𝓝 1))
    (a ρ g : ℝ) :
    Tendsto (fun k => correction a ρ g (w k) (u k) (N k)) atTop
      (𝓝 ((leaked ρ g μ):ℂ)) := by
  have hr := (R₀_continuous.tendsto 1).comp hu
  have hj := (R₂_continuous.tendsto 1).comp hu
  have hc := (((c_continuous a ρ g).tendsto 1).comp hu).ofReal
  have hh := ((((hj.const_mul ((g:ℂ)^2)).sub (((hc.pow 2).mul hr).div_const 2)).const_mul
    (I*(g*Real.sqrt ρ:ℝ))).mul hs.ratio.ofReal).div_const 4
  rw [R₂_one,R₀_one] at hh
  convert hh using 2
  · rfl
  unfold leaked
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

end Squeezing.Star
