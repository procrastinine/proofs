module

public import Squeezing.GraphEnergyRadialThird

@[expose] public section

/-!
# Squared-argument estimates for the detailed-balance kernels
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open Layer.Thermal
variable {x y a b : ℝ}

def sech2 (x : ℝ) := 1 - Real.tanh x ^ 2
def response (x : ℝ) := if x = 0 then 1 else Real.tanh x / x

theorem tanh_nn (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  simpa using tanh_increasing.monotone hx

theorem tanh_self (hx : 0 ≤ x) : Real.tanh x ≤ x := by
  rcases hx.eq_or_lt with rfl|hp
  · simp
  exact (AuxiliaryBlock.tanh_lt hp).le

theorem tanh_diff (x : ℝ) : HasDerivAt Real.tanh (sech2 x) x := by
  have he : 1 / Real.cosh x ^ 2 = sech2 x := by
    rw [sech2,Real.tanh_eq_sinh_div_cosh,div_pow]
    have hc := Real.cosh_pos x
    field_simp
    linarith only [Real.cosh_sq_sub_sinh_sq x]
  exact he ▸ tanh_derivative x

theorem sech2_nn (hx : 0 ≤ x) : 0 ≤ sech2 x :=
  sub_nonneg.mpr (pow_le_one₀ (tanh_nn hx) (Real.tanh_lt_one _).le)

theorem sech2_le (x : ℝ) : sech2 x ≤ 1 :=
  sub_le_self _ (sq_nonneg _)

theorem sech2_diff (x : ℝ) : HasDerivAt sech2 (-2*Real.tanh x*sech2 x) x := by
  convert! (((tanh_diff x).pow 2).const_sub 1) using 1
  ring

theorem sech2_down (hx : 0 ≤ x) (hy : x ≤ y) : sech2 y ≤ sech2 x :=
  sub_le_sub_left (pow_le_pow_left₀ (tanh_nn hx) (tanh_increasing.monotone hy) _) _

theorem secant {F D : ℝ → ℝ} (hd : ∀ t, HasDerivAt F (D t) t) (h : x < y) :
    ∃ t ∈ Set.Ioo x y, F y - F x = (y-x) * D t := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F D h
    (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
  exact ⟨t,ht,by rw [he,mul_div_cancel₀ _ (sub_pos.mpr h).ne']⟩

theorem response_bounds (hx : 0 ≤ x) : sech2 x ≤ response x ∧ response x ≤ 1 := by
  rcases hx.eq_or_lt with rfl|hp
  · simp [response,sech2]
  obtain ⟨t,ht,he⟩ := secant tanh_diff hp
  rw [Real.tanh_zero,sub_zero,sub_zero] at he
  simp only [response,hp.ne',↓reduceIte,he,mul_div_cancel_left₀ _ hp.ne']
  exact ⟨sech2_down ht.1.le ht.2.le,sech2_le _⟩

theorem response_id (x : ℝ) : x * response x = Real.tanh x := by
  by_cases hx : x = 0
  · simp [hx]
  simp only [response,hx,↓reduceIte,mul_div_cancel₀ _ hx]

theorem tanh_sech (hx : 0 ≤ x) : x * sech2 x ≤ 1 := by
  apply (mul_le_mul_of_nonneg_left (response_bounds hx).1 hx).trans
  rw [response_id]
  exact (Real.tanh_lt_one _).le

theorem tanh_lip (_hx : 0 ≤ x) (hy : x ≤ y) : Real.tanh y - Real.tanh x ≤ y-x := by
  rcases hy.eq_or_lt with rfl|hp
  · simp
  obtain ⟨t,ht,he⟩ := secant tanh_diff hp
  rw [he]
  exact mul_le_of_le_one_right (sub_nonneg.mpr hy) (sech2_le _)

theorem sech2_lip (hx : 0 ≤ x) (hy : x ≤ y) : |sech2 y - sech2 x| ≤ y^2-x^2 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (sech2_down hx hy)),sech2,sech2]
  have he := mul_le_mul (tanh_lip hx hy) (add_le_add (tanh_self (hx.trans hy)) (tanh_self hx))
    (add_nonneg (tanh_nn (hx.trans hy)) (tanh_nn hx)) (sub_nonneg.mpr hy)
  linarith only [he]

theorem response_lip (hx : 0 ≤ x) (hy : x ≤ y) : |response y - response x| ≤ y^2-x^2 := by
  rcases hy.eq_or_lt with rfl|hp
  · simp
  have hp' := hx.trans_lt hp
  obtain ⟨t,ht,he⟩ := secant tanh_diff hp
  have hs : |sech2 t - response x| ≤ y^2 := by
    have h₁ := sech2_down hx hy
    have h₂ := sech2_down (hx.trans ht.1.le) ht.2.le
    have h₃ := pow_le_pow_left₀ (tanh_nn hp'.le) (tanh_self hp'.le) 2
    rw [abs_le]
    have hd : 1-sech2 y ≤ y^2 := by unfold sech2; linarith only [h₃]
    constructor <;> linarith only [h₁,h₂,h₃,(response_bounds hx).1,
      (response_bounds hx).2,sech2_le t,hd]
  have hh : y*(response y - response x) = (y-x)*(sech2 t - response x) := by
    linarith only [he,response_id x,response_id y]
  apply le_of_mul_le_mul_left _ hp'
  rw [←abs_of_pos hp',←abs_mul,abs_of_pos hp',hh,abs_mul,abs_of_nonneg (sub_nonneg.mpr hy)]
  have ha := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hy)
  linarith only [ha,mul_nonneg (mul_nonneg hx hp'.le) (sub_nonneg.mpr hy)]


end Squeezing.GraphEnergy.Radial
