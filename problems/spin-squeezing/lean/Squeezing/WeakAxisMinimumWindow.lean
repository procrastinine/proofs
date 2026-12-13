module

public import Squeezing.WeakAxisMinimumCosine

@[expose] public section

/-!
# The time interval up to shear N raised to the five-sixths power

Throughout this interval the single-site angle tends to zero. The
full spin error is small compared with the volume even at the upper
endpoint.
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


theorem ideal_late (hn : Tendsto n atTop atTop)
    (hz : Tendsto (fun k => z k/Real.sqrt (particles (n k))) atTop atTop)
    (hp : Tendsto (fun k => z k/particles (n k)) atTop (𝓝 0)) :
    Tendsto (fun k => polarization (n k) 1 (z k/particles (n k))) atTop (𝓝 0) ∧
    Tendsto (fun k => Mixed.shear (n k) 1 (z k/particles (n k))/Real.sqrt (particles (n k)))
      atTop (𝓝 0) ∧
    Tendsto (fun k => Mixed.determinant (n k) 1 (z k/particles (n k))/particles (n k))
      atTop (𝓝 (1/2)) := by
  have hc := cos_late hn hz hp (le_refl 1)
  simp only [one_mul] at hc
  have h₂ := (cos_late hn hz hp (by norm_num : (1:ℝ) ≤ 2)).2
  have hs : Tendsto (fun k => Real.sinc (z k/particles (n k))) atTop (𝓝 1) := by
    simpa only [Function.comp_apply,Real.sinc_zero] using!
      Real.continuous_sinc.continuousAt.tendsto.comp hp
  have hu := ((Diffusive.proportion hn 1).mul hs).mul hc.1
  rw [mul_zero] at hu
  have hb : Tendsto (fun k => Mixed.shear (n k) 1 (z k/particles (n k)) /
      Real.sqrt (particles (n k))) atTop (𝓝 0) := by
    apply hu.congr'
    filter_upwards with k
    rw [Mixed.shear,Diffusive.sine]
    ring
  refine ⟨?_,hb,?_⟩
  · have hh := hc.2.mul (Real.continuous_cos.continuousAt.tendsto.comp hp)
    rw [zero_mul] at hh
    exact hh.congr fun k => by simp [polarization,pow_succ]
  have hy := (Diffusive.inverse_particles_limit hn).add
    ((Diffusive.proportion hn 1).mul ((h₂.const_sub 1).div_const 2))
  have hd := hy.sub (hb.pow 2)
  norm_num at hd
  apply hd.congr'
  filter_upwards with k
  rw [div_pow,Real.sq_sqrt (size_pos _).le,Mixed.determinant,Mixed.excess]
  ring

def horizon (m : ℕ) := scale m * Real.sqrt (particles m)

theorem horizon_eq (m : ℕ) : horizon m = particles m ^ (5/6:ℝ) := by
  rw [horizon,scale,Real.sqrt_eq_rpow,←Real.rpow_add (size_pos _)]
  norm_num

theorem phase_small (hn : Tendsto n atTop atTop)
    (h₀ : ∀ᶠ k in atTop, 0 ≤ z k) (h₁ : ∀ᶠ k in atTop, z k ≤ horizon (n k)) :
    Tendsto (fun k => z k/particles (n k)) atTop (𝓝 0) := by
  have ht := (Real.tendsto_sqrt_atTop.comp (scale_top hn)).inv_tendsto_atTop
  apply squeeze_zero' (h₀.mono fun k hk => div_nonneg hk (size_pos _).le) _ ht
  filter_upwards [h₁] with k hk
  refine (div_le_div_of_nonneg_right hk (size_pos _).le).trans_eq ?_
  have hp := size_pos (n k)
  have hs := scale_positive (n k)
  rw [horizon,Pi.inv_apply,Function.comp_apply,←one_div,div_eq_div_iff (by positivity) (by positivity),
    mul_comm (scale _),mul_assoc,←root_scale,one_mul,←sq,Real.sq_sqrt hp.le]

theorem error_small (hn : Tendsto n atTop atTop) (he : Tendsto δ atTop (𝓝 0))
    (hd : ∀ᶠ k in atTop, 0 ≤ δ k) (h₀ : ∀ᶠ k in atTop, 0 ≤ z k)
    (h₁ : ∀ᶠ k in atTop, z k ≤ horizon (n k)) :
    Tendsto (fun k => tolerance (n k) (z k) (δ k)/Real.sqrt (particles (n k)))
      atTop (𝓝 0) := by
  have ht := (Real.tendsto_sqrt_atTop.comp (particles_top hn)).inv_tendsto_atTop
  have hu := (he.const_mul 2).mul (ht.add_const 1)
  rw [mul_zero,zero_mul] at hu
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards [hd,h₀] with k hk hl
    have := size_pos (n k)
    have := scale_positive (n k)
    unfold tolerance
    positivity
  filter_upwards [hd,h₁] with k hk hl
  have hp := Real.sqrt_pos.mpr (size_pos (n k))
  have hs := scale_positive (n k)
  have hx : z k/scale (n k) ≤ Real.sqrt (particles (n k)) := (div_le_iff₀' hs).mpr hl
  rw [tolerance,mul_div_assoc,Pi.inv_apply,Function.comp_apply]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (div_le_div_of_nonneg_right (add_le_add le_rfl hx) hp.le).trans_eq
    (by rw [add_div,one_div,div_self hp.ne'])

end Minimum
end Squeezing.WeakAxis
