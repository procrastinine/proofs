module

public import Squeezing.WeakAxisMinimumLimits

@[expose] public section

/-!
# Measured cost after the contrast disappears

Whenever the mean spin remains nonzero, the product of the cost and
the squared magnetization tends to one in the dephased range. Thus
even tiny residual signals cannot support a better minimum there.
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


variable {ρ : ∀ k, Op (n k+2)}

theorem scaled_noise (hn : Tendsto n atTop atTop)
    (hc : ∀ᶠ k in atTop, Centered (ρ k)) (hp : ∀ᶠ k in atTop, magnetization (ρ k) ≠ 0)
    (hd : Tendsto (fun k => spinDet (ρ k)/particles (n k)) atTop (𝓝 (1/2)))
    (hy : Tendsto (fun k => secondY (ρ k)/particles (n k)) atTop (𝓝 (1/2))) :
    Tendsto (fun k => magnetization (ρ k)^2 * cost (ρ k)) atTop (𝓝 1) := by
  have hs : (1:ℝ)/2 ≠ 0 := by norm_num
  have hz := (Diffusive.inverse_particles_limit hn).add hy
  rw [zero_add] at hz
  have hl := hd.div hz hs
  have hu := hd.div hy hs
  rw [div_self hs] at hl hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [hc,hp] with k hk hq
    have ht := mul_le_mul_of_nonneg_left (divided_bounds hk hq).1 (sq_nonneg (magnetization (ρ k)))
    refine le_trans (le_of_eq ?_) ht
    rw [Pi.div_apply,←add_div,div_div_div_cancel_right₀ (size_pos _).ne',
      div_mul_eq_div_div_swap,mul_div_cancel₀ _ (pow_ne_zero _ hq)]
  filter_upwards [hc,hp] with k hk hq
  have ht := mul_le_mul_of_nonneg_left (divided_bounds hk hq).2 (sq_nonneg (magnetization (ρ k)))
  refine ht.trans_eq ?_
  rw [Pi.div_apply,div_div_div_cancel_right₀ (size_pos _).ne',
    div_mul_eq_div_div_swap,mul_div_cancel₀ _ (pow_ne_zero _ hq)]

theorem Protocol.post_collapse (p : Protocol n H a δ)
    (hz : Tendsto (fun k => (a k*t k/2)/Real.sqrt (particles (n k))) atTop atTop)
    (h₁ : ∀ᶠ k in atTop, a k*t k/2 ≤ horizon (n k))
    (hp : ∀ᶠ k in atTop, magnetization (quench (H k) (t k)) ≠ 0) :
    Tendsto (fun k => magnetization (quench (H k) (t k))) atTop (𝓝 0) ∧
    Tendsto (fun k => magnetization (quench (H k) (t k))^2 * cost (quench (H k) (t k)))
      atTop (𝓝 1) ∧
    Tendsto (fun k => cost (quench (H k) (t k))) atTop atTop := by
  obtain ⟨hm,_,hd,hy⟩ := p.dephase hz h₁
  have hc : ∀ᶠ k in atTop, Centered (quench (H k) (t k)) := by
    filter_upwards [p.symmetric,p.charge,p.reflection] with k hk hq hr
    exact quench_centered hk hq hr _
  have hs := scaled_noise p.size hc hp hd hy
  refine ⟨hm,hs,tendsto_atTop.2 ?_⟩
  intro b
  have hl := (hm.pow 2).mul_const b
  rw [zero_pow (by decide : 2 ≠ 0),zero_mul] at hl
  filter_upwards [hp,hl.eventually_lt hs zero_lt_one] with k hk hu
  exact ((mul_lt_mul_iff_right₀ (sq_pos_of_ne_zero hk)).mp hu).le

end Minimum
end Squeezing.WeakAxis
