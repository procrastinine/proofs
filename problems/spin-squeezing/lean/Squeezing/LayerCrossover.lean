module

public import Squeezing.LayerThreshold

@[expose] public section

/-!
# The crossover at a cube-root hidden layer

The coupled model has an exact limiting cost at any fixed hidden
fraction. Around the subextensive threshold, $M$ of order $N^{1/3}$
adds a finite term to the leading coefficient of the measured
squeezing cost.
-/

noncomputable section
namespace Squeezing.Layer

open ChainOperators Exchange Mixed OAT CubicTime Filter
open scoped Topology

variable {n M : ℕ → ℕ} {b τ c r : ℝ} {K : (k : ℕ) → Op (n k+2)}

theorem denominator_limit (hn : Tendsto n atTop atTop)
    (h : Tendsto (fun k => sizeRatio (n k) (M k)) atTop (𝓝 c)) :
    Tendsto (fun k => ((n k:ℝ)+M k+1)/particles (n k)) atTop (𝓝 (1+c)) := by
  have ht := (h.const_add 1).sub ((inverse_limit.pow 3).comp hn)
  rw [zero_pow (by decide : 3≠0),sub_zero] at ht
  apply ht.congr'
  filter_upwards with k
  rw [Function.comp_apply,inv_pow,scale_cube,sizeRatio,particles]
  field_simp
  ring

theorem fraction_limit (hn : Tendsto n atTop atTop)
    (h : Tendsto (fun k => sizeRatio (n k) (M k)) atTop (𝓝 c)) :
    Tendsto (fun k => loss (n k) (M k)) atTop (𝓝 (c/(1+c))) := by
  have hc : 0 ≤ c := ge_of_tendsto' h (fun _ => by unfold sizeRatio particles; positivity)
  apply (h.div (denominator_limit hn h) (by positivity)).congr'
  filter_upwards with k
  have hs := size_pos (n k)
  rw [Pi.div_apply,sizeRatio,loss]
  field_simp

theorem scaled_limit (hn : Tendsto n atTop atTop) (hK : ∀ k, Rotational (K k))
    (hb : 0 < b) (hτ : 0 < τ) (V : (k : ℕ) → Config (M k) → ℝ) {z : ℕ → ℝ}
    (hL : Tendsto (fun k => z k*loss (n k) (M k)) atTop (𝓝 c))
    (hR : Tendsto (fun k => z k*retained (n k) (M k)/particles (n k+M k)^(2/3:ℝ))
      atTop (𝓝 r)) :
    Tendsto (fun k => z k *
      cost (reduced (M k) (bad (K k) (M k) b + hidden (V k)) (badTime b τ (n k) (M k))))
      atTop (𝓝 (c+r*coefficient 1 τ)) := by
  have ht := total_grows hn M
  have hp := (fullMean_limit τ).comp ht
  have hu := (hL.div (hp.pow 2) (by norm_num)).add (hR.mul ((full_limit hτ).comp ht))
  rw [one_pow,div_one] at hu
  apply hu.congr'
  filter_upwards [hp.eventually (eventually_gt_nhds zero_lt_one)] with k hk
  have h₁ := Real.rpow_pos_of_pos (size_pos (n k+M k)) (2/3:ℝ)
  have h₂ : 0 < fullMean (n k+M k) τ := hk
  rw [bad_cost (hK k) hb _ h₂]
  simp only [Pi.div_apply,Function.comp_apply]
  rw [mul_add,←mul_assoc,←mul_div_assoc,←mul_assoc (z k) (retained _ _),
    div_mul_cancel₀ _ h₁.ne']

theorem fixed_fraction (hn : Tendsto n atTop atTop) (hK : ∀ k, Rotational (K k))
    (hb : 0 < b) (hτ : 0 < τ) (V : (k : ℕ) → Config (M k) → ℝ)
    (h : Tendsto (fun k => sizeRatio (n k) (M k)) atTop (𝓝 c)) :
    Tendsto (fun k =>
      cost (reduced (M k) (bad (K k) (M k) b + hidden (V k)) (badTime b τ (n k) (M k))))
      atTop (𝓝 (c/(1+c))) := by
  have ht := total_grows hn M
  have hp := (fullMean_limit τ).comp ht
  have hL := fraction_limit hn h
  have hu := (hL.div (hp.pow 2) (by norm_num)).add
    ((retained_limit hL).mul ((full_vanishes hτ).comp ht))
  rw [one_pow,div_one,mul_zero,add_zero] at hu
  apply hu.congr'
  filter_upwards [hp.eventually (eventually_gt_nhds zero_lt_one)] with k hk
  exact (bad_cost (hK k) hb (V k) (τ:=τ) hk).symm

theorem subextensive (hn : Tendsto n atTop atTop)
    (h : Tendsto (fun k => (M k:ℝ)/scale (n k)) atTop (𝓝 c)) :
    Tendsto (fun k => sizeRatio (n k) (M k)) atTop (𝓝 0) := by
  have hu := h.mul (MixedNoise.inverse_square.comp hn)
  rw [mul_zero] at hu
  apply hu.congr'
  filter_upwards with k
  have hs := scale_positive (n k)
  rw [Function.comp_apply,sizeRatio,←scale_cube]
  field_simp

theorem scaled_loss (hn : Tendsto n atTop atTop)
    (h : Tendsto (fun k => (M k:ℝ)/scale (n k)) atTop (𝓝 c)) :
    Tendsto (fun k => particles (n k)^(2/3:ℝ)*loss (n k) (M k)) atTop (𝓝 c) := by
  have hu := h.div (denominator_limit hn (subextensive hn h)) (by norm_num)
  rw [add_zero,div_one] at hu
  apply hu.congr'
  filter_upwards with k
  have hs := scale_positive (n k)
  rw [Pi.div_apply,loss,←scale_square,←scale_cube]
  field_simp

theorem scaled_retained
    (h : Tendsto (fun k => sizeRatio (n k) (M k)) atTop (𝓝 0)) :
    Tendsto (fun k => particles (n k)^(2/3:ℝ)*retained (n k) (M k)/
      particles (n k+M k)^(2/3:ℝ)) atTop (𝓝 1) := by
  have ht := (h.const_add 1).rpow_const (p:=(2/3:ℝ)) (Or.inl (by norm_num))
  rw [add_zero,Real.one_rpow] at ht
  have hu := (retained_limit (loss_iff.mpr h)).div ht one_ne_zero
  rw [sub_zero,div_one] at hu
  apply hu.congr'
  filter_upwards with k
  have hn := size_pos (n k)
  have hm := size_pos (n k+M k)
  have he : 1+sizeRatio (n k) (M k) = particles (n k+M k)/particles (n k) := by
    rw [sizeRatio,show particles (n k+M k) = particles (n k) + M k by
      unfold particles
      push_cast
      ring]
    field_simp
  rw [Pi.div_apply,he,Real.div_rpow hm.le hn.le,div_div_eq_mul_div,mul_comm]

theorem crossover (hn : Tendsto n atTop atTop) (hK : ∀ k, Rotational (K k))
    (hb : 0 < b) (hτ : 0 < τ) (V : (k : ℕ) → Config (M k) → ℝ)
    (h : Tendsto (fun k => (M k:ℝ)/scale (n k)) atTop (𝓝 c)) :
    Tendsto (fun k => particles (n k)^(2/3:ℝ) *
      cost (reduced (M k) (bad (K k) (M k) b + hidden (V k)) (badTime b τ (n k) (M k))))
      atTop (𝓝 (c+coefficient 1 τ)) := by
  simpa only [one_mul] using! scaled_limit hn hK hb hτ V (scaled_loss hn h)
    (scaled_retained (subextensive hn h))

end Squeezing.Layer
