module

public import Squeezing.MixedRemainder
public import Squeezing.CubicTime
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-!
# Angles on the cube-root time scale

The angle may depend on the size in any way for which $N^{2/3}\mu$
has a finite positive limit. In particular small timing errors that
vanish on this scale preserve the leading constant.
-/

noncomputable section
namespace Squeezing.Mixed

open Filter OAT CubicTime
open scoped Topology

def Window (μ : ℕ → ℝ) (a : ℝ) :=
  Tendsto (fun n => scale n^2 * μ n) atTop (𝓝 a)

def twistAngle (a : ℝ) (n : ℕ) := a / particles n^(2/3:ℝ)

theorem scale_positive (n : ℕ) : 0 < scale n := by unfold scale particles; positivity

theorem scale_square (n : ℕ) : scale n^2 = particles n^(2/3:ℝ) := by
  unfold scale
  rw [←Real.rpow_mul_natCast (size_pos n).le]
  norm_num

theorem fixed_window (a : ℝ) : Window (twistAngle a) a := by
  apply (tendsto_const_nhds (x:=a)).congr'
  filter_upwards with n
  rw [twistAngle,←scale_square,mul_div_cancel₀ _ (pow_ne_zero _ (scale_positive n).ne')]

theorem inverse_limit : Tendsto (fun n => (scale n)⁻¹) atTop (𝓝 0) := by
  have hn : Tendsto particles atTop atTop := by
    exact tendsto_atTop_mono (fun n => show (n:ℝ) ≤ particles n by
      unfold particles
      linarith) tendsto_natCast_atTop_atTop
  exact tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop
    (by norm_num : (0:ℝ) < 1/3)).comp hn)

def fraction (c : ℝ) (n : ℕ) := ((n:ℝ)+c)/scale n^3

theorem fraction_limit (c : ℝ) : Tendsto (fraction c) atTop (𝓝 1) := by
  have ht := tendsto_const_nhds (x:=(1:ℝ)) |>.add ((inverse_limit.pow 3).const_mul (c-2))
  simp only [zero_pow (by decide : 3 ≠ 0),mul_zero,add_zero] at ht
  apply ht.congr'
  filter_upwards with n
  rw [fraction,inv_pow,scale_cube,particles]
  field_simp
  ring

variable {μ : ℕ → ℝ} {a : ℝ}

theorem Window.vanish (h : Window μ a) : Tendsto μ atTop (𝓝 0) := by
  have ht := (show Tendsto _ _ _ from h).mul (inverse_limit.pow 2)
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero] at ht
  apply ht.congr'
  filter_upwards with n
  have hp := scale_positive n
  field_simp

theorem Window.small (h : Window μ a) : ∀ᶠ n in atTop, 2*Real.sin (μ n)^2 ≤ 1 := by
  have ht := ((Real.continuous_sin.continuousAt.tendsto.comp h.vanish).pow 2).const_mul 2
  simp only [Real.sin_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at ht
  exact ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1))

theorem Window.sine (h : Window μ a) (ha : 0 < a) :
    Tendsto (fun n => scale n^2*Real.sin (μ n)) atTop (𝓝 a) := by
  unfold Window at h
  have hp : ∀ᶠ n in atTop, μ n ≠ 0 := by
    filter_upwards [h.eventually (lt_mem_nhds ha)] with n hn
    exact right_ne_zero_of_mul (ne_of_gt hn)
  have ht := Real.tendsto_sin_div_nhdsNE_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨Window.vanish h,hp⟩)
  have hu := h.mul ht
  rw [mul_one] at hu
  apply hu.congr'
  filter_upwards [hp] with n hn
  simp only [Function.comp_apply]
  field_simp

theorem Window.cosine (h : Window μ a) (k : ℕ → ℕ) (hk : ∀ n, k n ≤ n+2) :
    Tendsto (fun n => Real.cos (μ n)^k n) atTop (𝓝 1) := by
  have hcos := Real.continuous_cos.continuousAt.tendsto.comp h.vanish
  rw [Real.cos_zero] at hcos
  have h0 := hcos.eventually (le_mem_nhds zero_lt_one)
  have ht := (show Tendsto _ _ _ from h).pow 2 |>.mul inverse_limit
  rw [mul_zero] at ht
  have hl := (tendsto_const_nhds (x:=(1:ℝ))).sub ht
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [h0] with n hn
    have hk' : (k n:ℝ) ≤ particles n := by unfold particles; exact_mod_cast hk n
    have hu := OAT.power_loss (k n) _ hn (Real.cos_le_one (μ n))
    have hv := mul_le_mul hk'
      (show 1 - Real.cos (μ n) ≤ μ n^2 by
        linarith only [Real.one_sub_sq_div_two_le_cos (x:=μ n),sq_nonneg (μ n)])
      (sub_nonneg.mpr (Real.cos_le_one _)) (size_pos n).le
    have he : (scale n^2*μ n)^2*(scale n)⁻¹ = particles n*μ n^2 := by
      have hp := scale_positive n
      rw [←scale_cube]
      field_simp
    rw [he]
    simp only [Function.comp_apply] at hu
    linarith only [hu,hv]
  · filter_upwards [h0] with n hn
    exact pow_le_one₀ hn (Real.cos_le_one _)

theorem Window.polarization_limit (h : Window μ a) (p : ℝ) :
    Tendsto (fun n => polarization n p (μ n)) atTop (𝓝 p) := by
  simpa only [mul_one,polarization] using!
    (h.cosine (fun n => n+1) (by intro n; omega)).const_mul p

theorem Window.shear_limit (h : Window μ a) (ha : 0 < a) (p : ℝ) :
    Tendsto (fun n => shear n p (μ n)/scale n) atTop (𝓝 (p*a)) := by
  have ht := (((fraction_limit 1).mul_const p).mul (h.sine ha)).mul
    (h.cosine id (by intro n; simp))
  rw [one_mul,mul_one] at ht
  apply ht.congr'
  filter_upwards with n
  have hp := scale_positive n
  simp only [shear,fraction,id_eq]
  field_simp

end Squeezing.Mixed
