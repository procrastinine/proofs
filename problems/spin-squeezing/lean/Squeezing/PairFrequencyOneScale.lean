module

public import Squeezing.PairFrequencyOneBounds

@[expose] public section

/-!
# Rescaling the asymmetric shift

The time-dependent correction is an integrable sum over the full
half-line when γ < 1. At higher exponents the nonoscillating term
can be separated exactly, with the grid density kept at its finite
volume value.
-/

noncomputable section
namespace Squeezing.PairNoise.Frequency.One
open MeasureTheory Set

variable {d : ℕ} {N γ W t : ℝ}

def primitive (γ x : ℝ) := x^(1-1/γ:ℝ)/(1-1/γ)

theorem mu_scale (hN : 0 < N) (hd : 0 < d) (hγ : 0 < γ) (hW : 0 < W) (g : ℝ)
    (ht : 0 < t) :
    mu N d γ W g t / t^(1-γ) = scale γ W (d/N) g * sum d (mesh d γ W t) (velocity γ) := by
  have he (j : Fin d) :
      g^2/freq d γ W j * (1-Real.sinc (freq d γ W j*t)) =
      g^2*t*velocity γ (right (mesh d γ W t) j.val) := by
    have hj := freq_pos γ hW j
    rw [velocity,freq_mesh hγ hW ht]
    field_simp
  simp_rw [mu,shift,he,←Finset.mul_sum]
  rw [scale,sum,mesh,Real.rpow_sub ht,Real.rpow_one,Real.mul_rpow hW.le ht.le]
  field_simp

theorem sum_add (d : ℕ) (h : ℝ) (f g : ℝ → ℝ) :
    sum d h (fun x => f x + g x) = sum d h f + sum d h g := by
  rw [sum,sum,sum,Finset.sum_add_distrib,mul_add]

theorem sum_sub (d : ℕ) (h : ℝ) (f g : ℝ → ℝ) :
    sum d h (fun x => f x - g x) = sum d h f - sum d h g := by
  rw [sum,sum,sum,Finset.sum_sub_distrib,mul_sub]

theorem split (γ x : ℝ) : velocity γ x = inverse γ x - oscillation γ x := by
  unfold velocity inverse oscillation
  by_cases hx : x^(1/γ:ℝ) = 0
  · rw [hx]; simp
  rw [Real.sinc_of_ne_zero hx]
  field_simp

theorem primitive_mesh (hd : 0 < d) (hγ : 1 < γ) (hW : 0 < W) (ht : 0 < t) :
    primitive γ (d*mesh d γ W t) = W^γ/(W*t^(1-γ))*γ/(γ-1) := by
  have hp := zero_lt_one.trans hγ
  rw [primitive,mesh,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne'),
    ← Real.rpow_mul (by positivity),show γ*(1-1/γ) = γ-1 by field_simp,
    Real.mul_rpow hW.le ht.le,Real.rpow_sub hW γ 1,Real.rpow_one,
    show (1:ℝ)-γ = -(γ-1) by ring,Real.rpow_neg ht.le]
  have hh : 0 < 1-1/γ := by rw [sub_pos,div_lt_one hp]; exact hγ
  field_simp

theorem center_scale (hN : 0 < N) (hd : 0 < d) (hγ : 1 < γ) (hW : 0 < W) (g : ℝ)
    (ht : 0 < t) :
    center N d γ W g / t^(1-γ) = scale γ W (d/N) g * primitive γ (d*mesh d γ W t) := by
  rw [center,scale,primitive_mesh hd hγ hW ht]
  have := sub_pos.mpr hγ
  field_simp

theorem centered_scale (hN : 0 < N) (hd : 0 < d) (hγ : 1 < γ) (hW : 0 < W) (g : ℝ)
    (ht : 0 < t) :
    (center N d γ W g - mu N d γ W g t) / t^(1-γ) =
      scale γ W (d/N) g * (sum d (mesh d γ W t) (oscillation γ) +
        (primitive γ (d*mesh d γ W t) - sum d (mesh d γ W t) (inverse γ))) := by
  rw [sub_div,center_scale hN hd hγ hW g ht,mu_scale hN hd (zero_lt_one.trans hγ) hW g ht,
    show velocity γ = (fun x => inverse γ x-oscillation γ x) from funext (split γ),sum_sub]
  ring

theorem flat_scale (hN : 0 < N) (hd : 0 < d) (hW : 0 < W) (g : ℝ) (ht : 0 < t) :
    mu N d 1 W g t = scale 1 W (d/N) g *
      (sum d (mesh d 1 W t) residual + sum d (mesh d 1 W t) harmonic) := by
  have he := mu_scale hN hd zero_lt_one hW g ht
  rw [sub_self,Real.rpow_zero,div_one] at he
  rw [he,show residual = (fun x => velocity 1 x - harmonic x) from rfl,sum_sub,sub_add_cancel]

theorem low_integral (hγ : 0 < γ) :
    (∫ x in Ioi (0:ℝ), velocity γ x) = γ * lowIntegral γ := by
  rw [lowIntegral,←integral_comp_rpow_Ioi_of_pos hγ,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  dsimp only
  rw [smul_eq_mul,velocity,←Real.rpow_mul hv.le,mul_one_div_cancel hγ.ne',Real.rpow_one,
    show γ-2 = γ-1-1 by ring,Real.rpow_sub hv (γ-1) 1,Real.rpow_one]
  ring

theorem high_integral (hγ : 0 < γ) :
    (∫ x in Ioi (0:ℝ), oscillation γ x) = γ * highIntegral γ := by
  rw [highIntegral,←integral_comp_rpow_Ioi_of_pos hγ,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  dsimp only
  rw [smul_eq_mul,oscillation,←Real.rpow_mul hv.le,mul_one_div_cancel hγ.ne',Real.rpow_one,
    show γ-3 = γ-1-2 by ring,Real.rpow_sub hv (γ-1) 2,Real.rpow_two]
  ring

end Squeezing.PairNoise.Frequency.One
