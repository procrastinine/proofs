module

public import Squeezing.WeakAxisMinimumCurve

@[expose] public section

/-!
# Uniform decay of the collective contrast beyond the collapse

An elementary bound on a power of a number between zero and one
already controls the product of a cosine power and the scaled shear.
Only small single-site angles are used.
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


variable {m : ℕ} {x y d : ℝ}

theorem power_bound (hx : 0 ≤ x) (hx' : x ≤ 1) (m : ℕ) :
    (m:ℝ)*(1-x)*x^m ≤ 1-x^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,pow_succ]
    have hh := mul_le_mul_of_nonneg_left (pow_le_one₀ hx hx' (n:=m+1))
      (sub_nonneg.mpr hx')
    rw [pow_succ] at hh
    linarith only [hh,mul_le_mul_of_nonneg_right ih hx]

theorem small_argument (hx : 1/2 ≤ Real.sinc (x/2)) :
    x^2/8 ≤ 1-Real.cos x := by
  have he : Real.cos x = 1-2*Real.sin (x/2)^2 := by
    conv_lhs => rw [show x = 2*(x/2) by ring,Real.cos_two_mul',Real.cos_sq']
    ring
  rw [he,Diffusive.sine]
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hx 2
  linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg x)]

theorem cosine_cap (hm : 2 ≤ m) (hy : 1 ≤ y) (d : ℝ)
    (hc : 0 ≤ Real.cos (y*(d/particles m)))
    (hs : 1/2 ≤ Real.sinc (y*(d/particles m)/2)) :
    (d/Real.sqrt (particles m))^2 * Real.cos (y*(d/particles m))^m ≤ 16 := by
  have hn := size_pos m
  have hp : particles m ≤ 2*m := by
    have hx : (2:ℝ) ≤ m := by exact_mod_cast hm
    unfold particles
    linarith
  have hq : (d/Real.sqrt (particles m))^2 ≤ (2*m)*(y*(d/particles m))^2 := by
    rw [div_pow,Real.sq_sqrt hn.le,mul_pow,div_pow]
    have he : particles m ≤ 2*m*y^2 := by
      exact hp.trans (le_mul_of_one_le_right (by positivity) (by nlinarith))
    field_simp
    linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg d)]
  have hu := mul_le_mul_of_nonneg_left (small_argument hs)
    (show (0:ℝ) ≤ 2*m by positivity)
  have he := power_bound hc (Real.cos_le_one _) m
  have ht := pow_nonneg hc m
  linarith only [he,ht,mul_le_mul_of_nonneg_right hq ht,mul_le_mul_of_nonneg_right hu ht]

theorem cos_late (hn : Tendsto n atTop atTop)
    (hz : Tendsto (fun k => z k/Real.sqrt (particles (n k))) atTop atTop)
    (hp : Tendsto (fun k => z k/particles (n k)) atTop (𝓝 0)) (hy : 1 ≤ y) :
    Tendsto (fun k => z k/Real.sqrt (particles (n k))*
      Real.cos (y*(z k/particles (n k)))^(n k)) atTop (𝓝 0) ∧
    Tendsto (fun k => Real.cos (y*(z k/particles (n k)))^(n k)) atTop (𝓝 0) := by
  have hc : Tendsto (fun k => Real.cos (y*(z k/particles (n k)))) atTop (𝓝 1) := by
    simpa only [Function.comp_apply,mul_zero,Real.cos_zero] using!
      Real.continuous_cos.continuousAt.tendsto.comp (hp.const_mul y)
  have hs : Tendsto (fun k => Real.sinc (y*(z k/particles (n k))/2)) atTop (𝓝 1) := by
    simpa only [Function.comp_apply,mul_zero,zero_div,Real.sinc_zero] using!
      Real.continuous_sinc.continuousAt.tendsto.comp ((hp.const_mul y).div_const 2)
  have hh := hc.eventually_const_lt zero_lt_one
  have ht := hz.eventually (eventually_gt_atTop (0:ℝ))
  have hu : Tendsto (fun k => z k/Real.sqrt (particles (n k))*
      Real.cos (y*(z k/particles (n k)))^(n k)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ ((tendsto_const_nhds (x:=(16:ℝ))).div_atTop hz)
    · filter_upwards [hh,ht] with k hk hv
      exact mul_nonneg hv.le (pow_nonneg hk.le _)
    filter_upwards [hh,ht,hn.eventually (eventually_ge_atTop 2),
      hs.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)] with k hk hv hm hs'
    rw [le_div_iff₀' hv,←mul_assoc,←sq]
    exact cosine_cap hm hy _ hk.le hs'.le
  refine ⟨hu,?_⟩
  apply (hu.div_atTop hz).congr'
  filter_upwards [ht] with k hk
  rw [mul_div_cancel_left₀ _ hk.ne']

end Minimum
end Squeezing.WeakAxis
