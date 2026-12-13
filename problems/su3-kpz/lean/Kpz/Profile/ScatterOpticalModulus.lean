import Kpz.Profile.ScatterOpticalMeasure

/-!
# From the profile modulus to power estimates

The logarithmic modulus of the limiting quotient implies a global
Hölder bound of every order strictly less than one. The estimate at
order one half is enough for the optical interval.
-/
noncomputable section
open Matrix Filter Set MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile

open Kpz.Setting Kpz.Rows Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {G : ℝ → ℝ}

namespace Optical

/-- A power dominates the logarithmic loss at small separations. -/
lemma logarithmic_loss {θ : ℝ} (hθ : θ < 1) :
    ∃ C > 0, ∀ x : ℝ, 0 < x → x ≤ 1 → x*(1+Real.log x⁻¹)^11 ≤ C*x^θ := by
  let a := (1-θ)/11
  have ha : 0 < a := by unfold a; linarith
  refine ⟨(1+a⁻¹)^11,by positivity,fun x hx hx' => ?_⟩
  have hxi : 1 ≤ x⁻¹ := one_le_inv₀ hx |>.mpr hx'
  have hlog : 1+Real.log x⁻¹ ≤ (1+a⁻¹)*(x⁻¹)^a := by
    have hl := Real.log_le_rpow_div (inv_nonneg.mpr hx.le) ha
    rw [div_eq_inv_mul] at hl
    linarith [Real.one_le_rpow hxi ha.le]
  have hpow := pow_le_pow_left₀ (by linarith [Real.log_nonneg hxi]) hlog 11
  refine (mul_le_mul_of_nonneg_left hpow hx.le).trans_eq ?_
  rw [mul_pow,←Real.rpow_mul_natCast (inv_nonneg.mpr hx.le),
    ←Real.rpow_neg_eq_inv_rpow, mul_left_comm,mul_comm x,←Real.rpow_add_one hx.ne',
    show -(a*((11:ℕ):ℝ))+1 = θ by unfold a; push_cast; ring]

lemma rpow_quadratic {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 2) (t : ℝ) :
    |t|^p ≤ 1 + t^2 := by
  rcases le_total |t| 1 with ht|ht
  · exact (Real.rpow_le_one (abs_nonneg _) ht hp).trans (by nlinarith)
  refine (Real.rpow_le_rpow_of_exponent_le ht hp').trans ?_
  rw [Real.rpow_two,sq_abs]
  linarith

lemma holder_time {L θ : ℝ} (hL : 0 ≤ L) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hh : ∀ p y : ℝ, |G p-G y| ≤ L*|p-y|^θ) (p y t : ℝ) :
    |2*|t|^(4/3:ℝ)*G (p*|t|^(2/3:ℝ)) - 2*|t|^(4/3:ℝ)*G (y*|t|^(2/3:ℝ))| ≤
      2*L*|p-y|^θ*(1+t^2) := by
  rw [←mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*|t|^(4/3:ℝ))]
  refine (mul_le_mul_of_nonneg_left (hh _ _) (by positivity)).trans ?_
  rw [←sub_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _),
    ←Real.rpow_mul (abs_nonneg _)]
  have he : 2*|t|^(4/3:ℝ)*(L*(|p-y|^θ*|t|^((2/3:ℝ)*θ))) =
      2*L*|p-y|^θ*|t|^((4/3:ℝ)+(2/3:ℝ)*θ) := by
    rw [Real.rpow_add_of_nonneg (abs_nonneg t) (by norm_num) (by positivity)]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (rpow_quadratic (by positivity) (by linarith) _) (by positivity)

end Optical

theorem StrongLimit.holder (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0)
    (hm : ∃ L : ℝ, 0 < L ∧ ∀ p y : ℝ, |p-y| ≤ 1 →
      |G p-G y| ≤ L*|p-y| * (1+Real.log |p-y|⁻¹)^11)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ C > 0, ∀ p y : ℝ, |G p-G y| ≤ C*|p-y|^θ := by
  obtain ⟨A,hA,ha⟩ := h.bounded hd hH h0 ht
  obtain ⟨L,hL,hl⟩ := hm
  obtain ⟨B,hB,hb⟩ := Optical.logarithmic_loss hθ'
  have ha' : 0 < A := by linarith
  refine ⟨A+L*B,by positivity,fun p y => ?_⟩
  by_cases he : p = y
  · rw [he,sub_self,abs_zero]
    positivity
  rcases le_total |p-y| 1 with hx|hx
  · refine (hl p y hx).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hb _ (abs_pos.mpr (sub_ne_zero.mpr he)) hx) hL.le).trans
      (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha'.le) (by positivity))
  have hi : |G p-G y| ≤ A := by
    rw [abs_le]
    constructor <;> linarith [h.nonneg p,h.nonneg y,ha p,ha y]
  exact hi.trans ((le_add_of_nonneg_right (by positivity : 0 ≤ L*B)).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx hθ.le)))

end Kpz.Profile
