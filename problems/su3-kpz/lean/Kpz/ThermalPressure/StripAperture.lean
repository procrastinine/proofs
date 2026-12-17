import Kpz.ThermalPressure.StripJet

/-!
# Estimates for reducing the aperture of the rapidity strip
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open Jet Set
variable {t : ℝ}

/-- Fourth-power integrability leaves room for linear growth of the observed
lift and one dilation derivative. -/
lemma strip_fourth (x : ℝ) : strip x * (1+|x|)^4 ≤ 16 := by
  have h : 1+|x| ≤ 2*exp (π*|x|/4) := by
    linarith [abs_nonneg x,mul_nonneg (sub_nonneg.mpr pi_gt_three.le) (abs_nonneg x),
      Real.add_one_le_exp (π*|x|/4)]
  have h' : (1+|x|)^4 ≤ 16*exp (π*|x|) := by
    refine (pow_le_pow_left₀ (by positivity) h 4).trans_eq ?_
    rw [mul_pow,←Real.exp_nat_mul]
    ring_nf
  have he : exp (π*|x|) ≤ 2*cosh (π*x) := by
    rw [Real.cosh_eq]
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
      linarith [Real.exp_pos (-(π*x))]
    · rw [abs_of_nonpos hx,mul_neg]
      linarith [Real.exp_pos (π*x)]
  rw [strip,inv_mul_le_iff₀ (mul_pos (by norm_num) (cosh_pos _)),mul_comm _ (16:ℝ)]
  exact h'.trans (mul_le_mul_of_nonneg_left he (by norm_num))

lemma stripJet_fourth (j : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc (1/2:ℝ) 1, ∀ x,
      |stripJet j t x| * (1+|x|)^4 ≤ D := by
  obtain ⟨C,hC,hc⟩ := strip_jet_decay j
  refine ⟨C*16/(1/2)^(j+1),by positivity,fun t ht x => ?_⟩
  have hp : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  have ha : |x| ≤ |x/t| := by
    rw [abs_div,abs_of_pos hp]
    exact le_div_iff₀ hp |>.mpr (mul_le_of_le_one_right (abs_nonneg _) ht.2)
  simp only [stripJet,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,
    one_mul,abs_of_pos hp,div_mul_eq_mul_div]
  refine div_le_div₀ (by positivity) ?_ (by positivity)
    (pow_le_pow_left₀ (by norm_num) ht.1 _)
  refine (mul_le_mul (hc _) (pow_le_pow_left₀ (by positivity)
    (add_le_add_right ha 1) _) (by positivity)
    (mul_nonneg hC (strip_pos _).le)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (strip_fourth _) hC

lemma stripJet_dilation (j : ℕ) (x : ℝ) (ht : 0 < t) :
    HasDerivAt (fun t => stripJet j t x)
      ((x*stripJet (j+1) t x - (j+1:ℝ)*stripJet j t x)/t) t := by
  have hs := (strip_jet_smooth j).differentiable (by simp)
  have hx := (hasDerivAt_const t x).div (hasDerivAt_id' t) ht.ne'
  have hd := ((hs (x/t)).hasDerivAt.comp t hx).const_mul ((-1:ℝ)^j)
  exact (hd.div (hasDerivAt_pow (j+1) t) (pow_ne_zero _ ht.ne')).congr_deriv (by
    simp only [stripJet,iteratedDeriv_succ,Function.comp_apply,Nat.cast_add,Nat.cast_one,
      Nat.add_sub_cancel,pow_succ (-1:ℝ),pow_succ t]
    field_simp
    ring)

lemma stripJet_adjust (j : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc (1/2:ℝ) 1, ∀ x,
      |stripJet j t x - stripJet j 1 x| * (1+|x|) ≤ D*(1-t)*(1/(1+|x|)^2) := by
  obtain ⟨A,hA,ha⟩ := stripJet_fourth j
  obtain ⟨B,hB,hb⟩ := stripJet_fourth (j+1)
  let D := 2*(B+(j+1:ℝ)*A)
  refine ⟨D,by unfold D; positivity,fun t ht x => ?_⟩
  have hx : 0 < 1+|x| := by positivity
  have hh (s : ℝ) (hs : s ∈ Icc (1/2:ℝ) 1) :
      ‖(x*stripJet (j+1) s x - (j+1:ℝ)*stripJet j s x)/s‖ ≤ D/(1+|x|)^3 := by
    have hp : 0 < s := lt_of_lt_of_le (by norm_num) hs.1
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hp,le_div_iff₀ (by positivity),
      div_mul_eq_mul_div,div_le_iff₀ hp]
    refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (pow_nonneg hx.le 3)).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ j+1 by positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs.1 (show 0 ≤ D by unfold D; positivity))
    dsimp [D]
    nlinarith only [hb s hs x, mul_le_mul_of_nonneg_left (ha s hs x)
      (show (0:ℝ) ≤ j+1 by positivity), mul_nonneg (abs_nonneg (stripJet (j+1) s x))
      (pow_nonneg hx.le 3), mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ j+1)
      (abs_nonneg (stripJet j s x))) (mul_nonneg (pow_nonneg hx.le 3) (abs_nonneg x))]
  have he := (convex_Icc (1/2:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s (hs : s ∈ Icc (1/2:ℝ) 1) => (stripJet_dilation j x (lt_of_lt_of_le (by norm_num) hs.1)).hasDerivWithinAt)
    hh (show (1:ℝ) ∈ Icc (1/2:ℝ) 1 by norm_num) ht
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_sub_comm t,abs_of_nonneg (sub_nonneg.mpr ht.2)] at he
  refine (mul_le_mul_of_nonneg_right he hx.le).trans_eq ?_
  field_simp

end Kpz.ThermalPressure
