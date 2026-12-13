module

public import Squeezing.GraphEnergyRadialVariance

@[expose] public section

/-!
# Restoring slope and variance in the ordered phase
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open Layer.Thermal
variable {x y a b : ℝ}

variable {u m : ℝ} {F D : ℝ → ℝ}

theorem Kernel.expand (h : Kernel F D) (hx : 0 ≤ x) (y : ℝ) :
    |extend F D y - extend F D x - (y-x)*tangent D x| ≤ (y-x)^2 := by
  rcases le_or_gt 0 y with hy|hy
  · exact h.taylor hy _
  have he := h.taylor (le_refl (0:ℝ)) x
  rw [extend_nonneg _ _ le_rfl,Real.sqrt_zero,zero_div,h.zero] at he
  have hh := h.lip (le_refl (0:ℝ)) (show 0 ≤ Real.sqrt x / 2 by positivity)
  rw [div_pow,Real.sq_sqrt hx,abs_sub_comm] at hh
  have hf : |y/4 * (D 0 - D (Real.sqrt x / 2))| ≤ -(y*x)/2 := by
    rw [abs_mul,abs_div,abs_of_neg hy,abs_of_pos (by norm_num : (0:ℝ)<4)]
    refine (mul_le_mul_of_nonneg_left hh (div_nonneg (neg_nonneg.mpr hy.le) (by norm_num))).trans ?_
    linarith only [mul_nonpos_of_nonpos_of_nonneg hy.le hx]
  have hy' : extend F D y = y/4 * D 0 := by simp only [extend,hy,↓reduceIte]
  rw [hy',tangent,abs_le]
  rw [tangent,abs_le] at he
  rw [abs_le] at hf
  constructor <;> linarith only [he.1,he.2,hf.1,hf.2,
    mul_nonpos_of_nonpos_of_nonneg hy.le hx,sq_nonneg y]

theorem strict_sech (hx : 0 < x) : x * sech2 x < Real.tanh x := by
  obtain ⟨t,ht,he⟩ := secant tanh_diff hx
  rw [Real.tanh_zero,sub_zero,sub_zero] at he
  have hh := tanh_increasing ht.2
  rw [he]
  refine mul_lt_mul_of_pos_left (sub_lt_sub_left ?_ _) hx
  exact pow_lt_pow_left₀ hh (tanh_nn ht.1.le) (by decide : 2 ≠ 0)

def gapSlope (u m : ℝ) := u/2 * (1-u*(1-4*m^2)/2)

def lengthVariance (u m : ℝ) := m^2*(1-4*m^2)/(1-u*(1-4*m^2)/2)

theorem slope_pos (hm : Ordered u m) : 0 < gapSlope u m := by
  have hu := hm.positive
  have h := strict_sech (mul_pos hu hm.radius)
  rw [sech2,hm.stationary] at h
  apply mul_pos (half_pos hu)
  apply pos_of_mul_pos_left _ hm.radius.le
  linarith only [h]

theorem variance_pos (hm : Ordered u m) : 0 < lengthVariance u m := by
  have h₁ : 0 < 1-u*(1-4*m^2)/2 :=
    pos_of_mul_pos_right (slope_pos hm) (half_pos hm.positive).le
  have h₂ : 0 < 1-4*m^2 := by
    linarith only [pow_lt_pow_left₀ hm.bound hm.radius.le (by decide : 2 ≠ 0)]
  exact div_pos (mul_pos (pow_pos hm.radius 2) h₂) h₁

theorem slope_ratio (hm : Ordered u m) :
    gapSlope u m * lengthVariance u m = radialB u (m^2) := by
  have h₁ : 0 < 1-u*(1-4*m^2)/2 :=
    pos_of_mul_pos_right (slope_pos hm) (half_pos hm.positive).le
  rw [radialB_of_nonneg hm.positive (sq_nonneg _),Real.sqrt_sq hm.radius.le,
    hm.stationary,gapSlope,lengthVariance,mul_assoc (u/2),mul_div_cancel₀ _ h₁.ne']
  ring

theorem ordered_value (hm : Ordered u m) : radialH u (m^2) = u*m^2 := by
  rw [radialH_of_nonneg hm.positive (sq_nonneg _),Real.sqrt_sq hm.radius.le,hm.stationary]
  ring

theorem ordered_slope (hm : Ordered u m) :
    u - 2*u^2*tangent aSlope (4*u^2*m^2) = gapSlope u m := by
  have hr : response (u*m) = 2/u := by
    have hu := hm.positive
    have h := hm.radius
    have he := response_id (u*m)
    rw [hm.stationary] at he
    apply mul_left_cancel₀ (show u*m ≠ 0 by positivity)
    rw [he]
    field_simp
  rw [tangent,radial_root hm.positive,Real.sqrt_sq hm.radius.le,aSlope,hr,sech2,
    hm.stationary,gapSlope]
  have hu := hm.positive
  field_simp
  ring


end Squeezing.GraphEnergy.Radial
