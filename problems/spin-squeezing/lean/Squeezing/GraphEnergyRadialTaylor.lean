module

public import Squeezing.GraphEnergyRadialKernel

@[expose] public section

/-!
# A uniform Taylor remainder at the origin and at negative energies
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open Layer.Thermal
variable {x y a b : ℝ}

variable {F D : ℝ → ℝ}

namespace Kernel

theorem oscillation (h : Kernel F D) (hx : 0 ≤ x)
    (ha : a ∈ Set.Icc x y) (hb : b ∈ Set.Icc x y) :
    |D b - D a| ≤ 6*(y^2-x^2) := by
  rcases le_total a b with hab|hab
  · refine (h.lip (hx.trans ha.1) hab).trans ?_
    linarith only [pow_le_pow_left₀ hx ha.1 2,pow_le_pow_left₀ (hx.trans hb.1) hb.2 2]
  rw [abs_sub_comm]
  refine (h.lip (hx.trans hb.1) hab).trans ?_
  linarith only [pow_le_pow_left₀ hx hb.1 2,pow_le_pow_left₀ (hx.trans ha.1) ha.2 2]

theorem interval (h : Kernel F D) (hx : 0 ≤ x) (ha : a ∈ Set.Icc x y) :
    |F y - F x - (y^2-x^2)*D a| ≤ 12*(y^2-x^2)^2 := by
  rcases (ha.1.trans ha.2).eq_or_lt with rfl|hp
  · simp
  have hd (t : ℝ) : HasDerivAt (fun z => F z - z^2*D a) (2*t*(D t-D a)) t := by
    convert! (h.diff t).sub (((hasDerivAt_id' t).pow 2).mul_const (D a)) using 1
    ring
  obtain ⟨t,ht,he⟩ := secant hd hp
  have ht' : 0 ≤ t := hx.trans ht.1.le
  have hh : F y - F x - (y^2-x^2)*D a = 2*((y-x)*t)*(D t-D a) := by
    linarith only [he]
  have hb : (y-x)*t ≤ y^2-x^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr ht.2.le),
      mul_nonneg hx (sub_nonneg.mpr hp.le)]
  rw [hh,abs_mul,abs_of_nonneg (show 0 ≤ 2*((y-x)*t) from
    mul_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr hp.le) ht'))]
  have hx' := sub_nonneg.mpr (pow_le_pow_left₀ hx hp.le 2)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ 2 by norm_num))
    (h.oscillation hx ha ⟨ht.1.le,ht.2.le⟩) (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem square_taylor (h : Kernel F D) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |F y - F x - (y^2-x^2)*D x| ≤ 12*(y^2-x^2)^2 := by
  rcases le_total x y with he|he
  · exact h.interval hx ⟨le_rfl,he⟩
  rw [show F y - F x - (y^2-x^2)*D x = -(F x - F y - (x^2-y^2)*D x) by ring,
    abs_neg,sub_sq_comm (y^2)]
  exact h.interval hy ⟨he,le_rfl⟩

end Kernel

/-- The linear extension for negative arguments matches the derivative at zero. -/
def extend (F D : ℝ → ℝ) (x : ℝ) :=
  if x < 0 then (x/4)*D 0 else F (Real.sqrt x / 2)

def tangent (D : ℝ → ℝ) (x : ℝ) := D (Real.sqrt x / 2) / 4

theorem extend_nonneg (F D : ℝ → ℝ) (hx : 0 ≤ x) :
    extend F D x = F (Real.sqrt x / 2) := by
  simp only [extend,not_lt.mpr hx,↓reduceIte]

theorem Kernel.extend_square (h : Kernel F D) (x : ℝ) : extend F D (x^2) = F (x/2) := by
  rw [extend_nonneg _ _ (sq_nonneg _),Real.sqrt_sq_eq_abs]
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
  rw [abs_of_nonpos hx,neg_div,h.even]

theorem Kernel.tangent_bound (h : Kernel F D) (x : ℝ) : |tangent D x| ≤ 1 := by
  rw [tangent,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
  linarith only [h.bound (Real.sqrt x / 2) (by positivity)]

theorem Kernel.taylor (h : Kernel F D) (hy : 0 ≤ y) (x : ℝ) :
    |extend F D y - extend F D x - (y-x)*tangent D x| ≤ (y-x)^2 := by
  rw [extend_nonneg F D hy,tangent]
  rcases le_or_gt 0 x with hx|hp
  · rw [extend_nonneg F D hx]
    have hh := h.square_taylor (show 0 ≤ Real.sqrt x / 2 by positivity)
      (show 0 ≤ Real.sqrt y / 2 by positivity)
    rw [div_pow,div_pow,Real.sq_sqrt hx,Real.sq_sqrt hy] at hh
    rw [abs_le] at hh ⊢
    constructor <;> linarith only [hh.1,hh.2,sq_nonneg (y-x)]
  have hx := hp.le
  have hh := h.square_taylor (le_refl (0:ℝ)) (show 0 ≤ Real.sqrt y / 2 by positivity)
  rw [div_pow,Real.sq_sqrt hy,h.zero] at hh
  simp only [extend,hp,↓reduceIte,Real.sqrt_eq_zero_of_nonpos hx,zero_div]
  rw [abs_le] at hh ⊢
  constructor <;> linarith only [hh.1,hh.2,sq_nonneg y,sq_nonneg x,mul_nonpos_of_nonneg_of_nonpos hy hx]


end Squeezing.GraphEnergy.Radial
