module

public import Squeezing.GraphEnergyRadialHyperbolic

@[expose] public section

/-!
# Radial derivatives of both detailed-balance kernels
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open Layer.Thermal
variable {x y a b : ℝ}

/-- D is the derivative with respect to x², continued to the origin. -/
structure Kernel (F D : ℝ → ℝ) : Prop where
  zero : F 0 = 0
  even : ∀ x, F (-x) = F x
  diff : ∀ x, HasDerivAt F (2*x*D x) x
  bound : ∀ x, 0 ≤ x → |D x| ≤ 2
  lip : ∀ {x y}, 0 ≤ x → x ≤ y → |D y-D x| ≤ 6*(y^2-x^2)

def aFun (x : ℝ) := x * Real.tanh x
def aSlope (x : ℝ) := (response x + sech2 x)/2
def bFun (x : ℝ) := x^2 * sech2 x
def bSlope (x : ℝ) := sech2 x - x*sech2 x*Real.tanh x

theorem a_kernel : Kernel aFun aSlope := by
  constructor
  · simp [aFun]
  · intro x
    rw [aFun,Real.tanh_neg,neg_mul_neg,aFun]
  · intro x
    convert! (hasDerivAt_id' x).mul (tanh_diff x) using 1
    unfold aSlope
    linarith only [response_id x]
  · intro x hx
    rw [aSlope,abs_le]
    obtain ⟨h₁,h₂⟩ := response_bounds hx
    constructor <;> linarith only [h₁,h₂,sech2_nn hx,sech2_le x]
  intro x y hx hy
  have h₁ := abs_le.mp (response_lip hx hy)
  have h₂ := abs_le.mp (sech2_lip hx hy)
  rw [aSlope,aSlope,abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

def bCurv (x : ℝ) :=
  -3*sech2 x*Real.tanh x + 2*x*sech2 x*(Real.tanh x)^2 - x*sech2 x^2

theorem bSlope_diff (x : ℝ) : HasDerivAt bSlope (bCurv x) x := by
  convert! (sech2_diff x).sub
    (((hasDerivAt_id' x).mul (sech2_diff x)).mul (tanh_diff x)) using 1
  simp only [bCurv,Pi.mul_apply]
  ring

theorem bCurv_le (hx : 0 ≤ x) : |bCurv x| ≤ 6*x := by
  have ht := tanh_nn hx
  have hs := sech2_nn hx
  have ht' := (Real.tanh_lt_one x).le
  have hs' := sech2_le x
  have h₁ := (mul_le_of_le_one_left ht hs').trans (tanh_self hx)
  have h₂ := (mul_le_of_le_one_right (mul_nonneg hx hs) (pow_le_one₀ ht ht' (n:=2))).trans
    (mul_le_of_le_one_right hx hs')
  have h₃ := mul_le_of_le_one_right hx (pow_le_one₀ hs hs' (n:=2))
  rw [bCurv,abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,hx,mul_nonneg hs ht,
    mul_nonneg (mul_nonneg hx hs) (sq_nonneg (Real.tanh x)),mul_nonneg hx (sq_nonneg (sech2 x))]

theorem b_kernel : Kernel bFun bSlope := by
  constructor
  · simp [bFun]
  · intro x
    simp only [bFun,sech2,Real.tanh_neg,neg_sq]
  · intro x
    convert! ((hasDerivAt_id' x).pow 2).mul (sech2_diff x) using 1
    simp only [bSlope,Pi.pow_apply]
    ring
  · intro x hx
    have hh := mul_le_of_le_one_right (mul_nonneg hx (sech2_nn hx)) (Real.tanh_lt_one x).le
    rw [bSlope,abs_le]
    constructor <;> linarith only [hh,tanh_sech hx,sech2_nn hx,sech2_le x,
      mul_nonneg (mul_nonneg hx (sech2_nn hx)) (tanh_nn hx)]
  intro x y hx hy
  rcases hy.eq_or_lt with rfl|hp
  · simp
  obtain ⟨t,ht,he⟩ := secant bSlope_diff hp
  rw [he,abs_mul,abs_of_nonneg (sub_nonneg.mpr hy)]
  have hh := mul_le_mul_of_nonneg_left (bCurv_le (hx.trans ht.1.le)) (sub_nonneg.mpr hy)
  linarith only [hh,mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr ht.2.le),
    mul_nonneg (sub_nonneg.mpr hy) hx]


end Squeezing.GraphEnergy.Radial
