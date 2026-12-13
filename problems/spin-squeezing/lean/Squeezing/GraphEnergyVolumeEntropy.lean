module

public import Squeezing.GraphEnergyVolume
public import Squeezing.GraphEnergyMeanLevel

@[expose] public section

/-!
# Quartic entropy cost for small polarizations

The planar product trial has entropy per site given by the binary
spin entropy. Its quadratic entropy loss cancels the field energy
at the critical coupling. The remainder is bounded by a constant
throughout the chosen two-dimensional grid.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Volume
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace
open Finset

variable {N : ℕ} {u v p x y r t s : ℝ}

theorem entropy_lower (hp : 0 ≤ p) (hs : p^2 ≤ 1/2) :
    Real.log 2 - p^2/2 - 2*p^4 ≤ spinEntropy p := by
  have h : p ∈ Set.Ioo (-1:ℝ) 1 := ⟨by linarith,by nlinarith⟩
  have hr : 0 < 1-p^2 := by linarith
  have ha := (Real.self_le_sinh_iff.mpr (Real.artanh_nonneg hp)).trans
    (le_mul_of_one_le_right (Real.sinh_nonneg_iff.mpr (Real.artanh_nonneg hp))
      (Real.one_le_cosh (Real.artanh p)))
  rw [Real.sinh_artanh h,Real.cosh_artanh h,div_mul_div_comm,←sq,Real.sq_sqrt hr.le,mul_one] at ha
  have he : Real.artanh p*p ≤ p^2+2*p^4 := by
    apply (mul_le_mul_of_nonneg_right ha hp).trans
    rw [div_mul_eq_mul_div,div_le_iff₀ hr]
    linarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ p^4)]
  have hl := Real.log_le_sub_one_of_pos hr
  rw [spinEntropy,Real.cosh_artanh h,Real.log_mul (by norm_num) (by positivity),one_div,
    Real.log_inv,Real.log_sqrt hr.le]
  linarith only [he,hl]

theorem trial_score (hn : 0 < N) (hp : 0 ≤ p) (hs : N*p^2 ≤ width N u/2) :
    N*Real.log 2 - 1 ≤ N*spinEntropy p + N*u*p^2/4 := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hw : width N u ≤ N := by
    nlinarith only [width_sq hn u,hN]
  have hs' : p^2 ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < N)
    linarith only [hs,hw]
  have he := mul_le_mul_of_nonneg_left (entropy_lower hp hs') (Nat.cast_nonneg N)
  have hb : N*p^4 ≤ 1/4 := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < N)
    linarith only [pow_le_pow_left₀ (by positivity) hs 2,width_sq hn u]
  have hx := mul_le_mul_of_nonneg_left hs (le_max_right (2-u) 0)
  have hh := mul_le_mul_of_nonneg_right (le_max_left (2-u) 0)
    (by positivity : (0:ℝ) ≤ N*p^2)
  linarith only [he,hb,hx,hh,width_gap hn u]

end Squeezing.GraphEnergy.Volume
