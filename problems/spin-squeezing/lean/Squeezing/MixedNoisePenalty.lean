module

public import Squeezing.MixedNoiseTrial

@[expose] public section

/-!
# The added cost of independent rotation noise

Write $H$ and $V$ for the two initial second moments in units of
$N/4$. The noise penalty is $T=d(H+dV/2)/(p^2(1+B^2))$. It separates
the motion of the mean spin and the change of the transverse
fluctuations. The trial cost after averaging lies between $J+T$ and
$e^{2d}(J+T)$ at every size and variance $d$.
-/

noncomputable section
namespace Squeezing.MixedNoise

open ChainOperators Mixed
open scoped NNReal

variable {N : ℕ} {ρ : Op N}

def addedVariance (ρ : Op N) (d : ℝ) := d*(secondX ρ+d*secondY ρ/2)

def penalty (ρ : Op N) (d : ℝ) :=
  addedVariance ρ d / (magnetization ρ^2 * (1+cross ρ^2))

def relativeVariance (ρ : Op N) (d : ℝ) := N*d/(1+cross ρ^2)

theorem loss_square {d : ℝ} (hd : 0 ≤ d) :
    Real.exp (-d)*d^2 ≤ (1-Real.exp (-d))^2 ∧ (1-Real.exp (-d))^2 ≤ d^2 := by
  constructor
  · have h₁ := gaussian_loss (show 0 ≤ d/2 by positivity)
    rw [show 2*(d/2) = d by ring] at h₁
    have h₂ : attenuation d*d ≤ 1 - Real.exp (-d) := by
      rw [attenuation,neg_div]
      linarith only [h₁]
    have h₃ := pow_le_pow_left₀ (mul_nonneg (show 0 ≤ attenuation d from (Real.exp_pos _).le) hd) h₂ 2
    rwa [mul_pow,attenuation_sq] at h₃
  · apply pow_le_pow_left₀ (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd)))
    linarith only [Real.add_one_le_exp (-d)]

namespace Centered

theorem moments_nonnegative (h : Centered ρ) : 0 ≤ secondX ρ ∧ 0 ≤ secondY ρ := by
  obtain ⟨_,hx,_,hy,_⟩ := density_bounds h.size h.positive h.trace
  exact ⟨le_trans (by positivity) hx,hy⟩

theorem added_nonnegative (h : Centered ρ) (d : ℝ≥0) : 0 ≤ addedVariance ρ d := by
  obtain ⟨hx,hy⟩ := h.moments_nonnegative
  unfold addedVariance
  positivity

theorem penalty_nonnegative (h : Centered ρ) (d : ℝ≥0) : 0 ≤ penalty ρ d :=
  div_nonneg (h.added_nonnegative d) (by positivity)

theorem det_comparison (h : Centered ρ) (d : ℝ≥0) :
    Real.exp (-(d:ℝ))*(spinDet ρ+addedVariance ρ d) ≤ spinDet (common d ρ) ∧
    spinDet (common d ρ) ≤ spinDet ρ + addedVariance ρ d := by
  have hd : 0 ≤ (d:ℝ) := d.2
  obtain ⟨hx,hy⟩ := h.moments_nonnegative
  obtain ⟨hl,hu⟩ := loss_square hd
  have ht := h.det_nonnegative
  unfold spinDet at ht ⊢
  unfold addedVariance
  rw [average_secondY,average_cross,mul_pow,attenuation_sq]
  constructor
  · linear_combination (secondX ρ/2)*gaussian_loss hd + (secondY ρ/2)*hl
  · linear_combination (secondX ρ/2)*Real.add_one_le_exp (-(2*(d:ℝ))) +
      (secondY ρ/2)*hu + (secondY ρ-cross ρ^2)*Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd)

theorem trial_comparison (h : Centered ρ) (hp : magnetization ρ ≠ 0) (d : ℝ≥0) :
    trialCost ρ + penalty ρ d ≤ trialCost (common d ρ) ∧
    trialCost (common d ρ) ≤ Real.exp (2*(d:ℝ))*(trialCost ρ + penalty ρ d) := by
  let s := Real.exp (-(d:ℝ))
  let m := magnetization ρ^2
  let K := spinDet ρ + addedVariance ρ d
  have hs : 0 < s := Real.exp_pos _
  have hs' : s ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr d.2)
  have hm : 0 < m := sq_pos_of_ne_zero hp
  have hK : 0 ≤ K := add_nonneg h.det_nonnegative (h.added_nonnegative d)
  have he : Real.exp (2*(d:ℝ)) = 1/s^2 := by
    rw [show s^2 = Real.exp (-(2*(d:ℝ))) from attenuation_four _,Real.exp_neg,one_div,inv_inv]
  unfold trialCost penalty
  rw [←add_div,average_magnetization h.y,average_cross,mul_pow,mul_pow,attenuation_sq,he]
  obtain ⟨h₁,h₂⟩ := h.det_comparison d
  constructor
  · calc
      _ = s*K/(s*m*(1+cross ρ^2)) := by
        rw [mul_assoc s m,mul_div_mul_left _ _ hs.ne']
      _ ≤ s*K/(s*m*(1+s*cross ρ^2)) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (add_le_add_right
          (mul_le_of_le_one_left (sq_nonneg _) hs') _) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_right h₁ (by positivity)
  · calc
      _ ≤ K/(s*m*(1+s*cross ρ^2)) := div_le_div_of_nonneg_right h₂ (by positivity)
      _ ≤ K/(s^2*(m*(1+cross ρ^2))) := by
        apply div_le_div_of_nonneg_left hK (by positivity)
        linear_combination s*m*hs'
      _ = _ := by
        rw [div_mul_div_comm,one_mul]


theorem variance_bound (h : Centered ρ) (d : ℝ≥0) :
    (d:ℝ) ≤ 2*relativeVariance ρ d := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast h.size
  unfold relativeVariance
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
  linear_combination (d:ℝ)*h.cross_bound + (d:ℝ)*hn

theorem penalty_lower (h : Centered ρ) (hp : magnetization ρ ≠ 0) (d : ℝ≥0) :
    relativeVariance ρ d ≤ penalty ρ d := by
  obtain ⟨_,hx,_,hy,_⟩ := density_bounds h.size h.positive h.trace
  rw [relativeVariance,penalty,addedVariance,mul_comm (magnetization ρ^2),
    ←div_div,le_div_iff₀ (by positivity),div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linear_combination (d:ℝ)*hx + ((d:ℝ)^2/2)*hy

theorem penalty_upper (h : Centered ρ) {ε : ℝ} (he : 0 < ε)
    (hp : ε ≤ magnetization ρ^2) (d : ℝ≥0) :
    penalty ρ d ≤ relativeVariance ρ d*(1+(d:ℝ)/2)/ε := by
  obtain ⟨_,_,hx,_,hy⟩ := density_bounds h.size h.positive h.trace
  rw [relativeVariance,penalty,mul_comm (magnetization ρ^2),←div_div]
  refine div_le_div₀ (by positivity) ?_ he hp
  rw [div_mul_eq_mul_div,addedVariance]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linear_combination (d:ℝ)*hx + ((d:ℝ)^2/2)*hy

theorem trial_upper (h : Centered ρ) (hp : magnetization ρ ≠ 0) (d : ℝ≥0) :
    trialCost (common d ρ) ≤ Real.exp (2*(d:ℝ)) *
      (trialCost ρ + relativeVariance ρ d / magnetization ρ^2) := by
  have hs : 0 < Real.exp (-(d:ℝ)) := Real.exp_pos _
  have hs' : Real.exp (-(d:ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr d.2)
  have hd := h.det_nonnegative
  have he : spinDet (common d ρ) ≤ spinDet ρ + N*(d:ℝ) := by
    unfold spinDet at hd ⊢
    rw [average_cross,mul_pow,attenuation_sq]
    linear_combination secondY_upper h.size h.positive h.trace d +
      (secondY ρ - cross ρ^2)*hs'
  have hE : Real.exp (2*(d:ℝ)) = 1/Real.exp (-(d:ℝ))^2 := by
    rw [attenuation_four,Real.exp_neg,one_div,inv_inv]
  rw [trialCost,trialCost,relativeVariance,div_div,average_magnetization h.y,
    average_cross,mul_pow,mul_pow,attenuation_sq,hE]
  rw [mul_comm (1+cross ρ^2),←add_div,div_mul_div_comm,one_mul]
  refine div_le_div₀ (by positivity) he (by positivity) ?_
  linear_combination Real.exp (-(d:ℝ))*magnetization ρ^2 * hs'

end Centered

end Squeezing.MixedNoise
