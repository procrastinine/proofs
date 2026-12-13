module

public import Quench.Potts.BandJulia

/-!
# A quantitative inversion estimate at the two edges of the physical strip
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Inversion

open Real

variable {n : ℕ} {z : ℂ}

theorem quarter_cos (hx : |z.re| ≤ 1/4) : 1/2 ≤ cos (π*z.re) := by
  rw [← Real.cos_pi_div_three, ← cos_abs (π*z.re), abs_mul,abs_of_pos pi_pos]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    (by linarith [pi_pos]) (by nlinarith [pi_pos])

theorem quarter_sin (hx : 1/4 ≤ z.re) (hx' : z.re ≤ 3/4) : 1/2 ≤ sin (π*z.re) := by
  rw [← cos_sub_pi_div_two,show π*z.re-π/2 = π*(z-1/2).re by simp;ring]
  apply quarter_cos
  rw [Complex.sub_re, show (1/2:ℂ).re = 1/2 by norm_num]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem scale_loss (hx : |z.re| ≤ 1/4) :
    1 / (2 * exp (π*|z.im|)) ≤ 1 - ‖scale z‖^2 := by
  let b := (↑(π/2:ℝ):ℂ) * z
  have hd : Complex.cos b ≠ 0 := scale_denom (show |z.re| ≤ 1/2 by linarith)
  have h₁ : ‖Complex.cos b‖^2 - ‖Complex.sin b‖^2 = cos (π*z.re) := by
    have h : π*z.re = 2*b.re := by simp [b];ring
    rw [cos_norm,sin_norm,h,cos_two_mul]
    linarith [sin_sq_add_cos_sq b.re]
  have h₂ : ‖Complex.cos b‖^2 ≤ exp (π*|z.im|) := by
    refine le_trans (b := (cosh b.im)^2) ?_ ?_
    · rw [cos_norm,cosh_sq]
      nlinarith [sin_sq_add_cos_sq b.re,sq_nonneg (sin b.re)]
    have h : cosh b.im ≤ exp |b.im| := by
      rw [Real.cosh_eq]
      linarith [exp_le_exp.mpr (le_abs_self b.im), exp_le_exp.mpr (neg_le_abs b.im)]
    refine (pow_le_pow_left₀ (cosh_pos _).le h 2).trans_eq ?_
    rw [← exp_nat_mul]
    congr 1
    rw [show b.im = π/2*z.im by simp [b], abs_mul,abs_of_pos (by positivity : 0 < π/2)]
    push_cast
    ring
  have hp := pow_pos (norm_pos_iff.mpr hd) 2
  have he : ‖scale z‖^2 = ‖Complex.sin b‖^2 / ‖Complex.cos b‖^2 := by
    rw [scale, Complex.tan,norm_div,div_pow]
  rw [he]
  conv_rhs => lhs; rw [← div_self hp.ne']
  rw [← sub_div, h₁]
  rw [div_le_div_iff₀ (by positivity) hp]
  nlinarith [quarter_cos hx,exp_pos (π*|z.im|)]

theorem quartic_exp {t : ℝ} (ht : 0 < t) : exp (-t) ≤ (4/t)^4 := by
  have h := add_one_le_exp (t/4)
  have hs : 1/exp (t/4) ≤ 4/t := by
    rw [div_le_div_iff₀ (exp_pos _) ht]
    linarith
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hs 4)
  rw [one_div,inv_pow,← exp_nat_mul, ← exp_neg]
  norm_num
  linarith

theorem scale_quartic (hn : 0 < n) (hx : |z.re| ≤ 1/4) :
    ‖scale z‖^(2*n) ≤ (8 * exp (π*|z.im|) / n)^4 := by
  let E := exp (π*|z.im|)
  have hp : 0 < E := exp_pos _
  have he : ‖scale z‖^2 ≤ exp (-(1/(2*E))) := by
    linarith [scale_loss hx, add_one_le_exp (-(1/(2*E)))]
  rw [pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) he n).trans ?_
  rw [← exp_nat_mul, mul_neg, ← mul_div_assoc, mul_one]
  exact (quartic_exp (show 0 < n/(2*E) by positivity)).trans_eq
    (by change (4/((n:ℝ)/(2*E)))^4 = (8*E/n)^4;field_simp;ring)

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {l : ℝ}

omit [DecidableEq C] [Nonempty C] in
theorem q_le (hq : q C = (2*cos l)^2) : q C ≤ 4 := by
  rw [hq]
  nlinarith [sin_sq_add_cos_sq l, sq_nonneg (sin l)]

theorem complex_loss (L : RowLine C (finRotate n)) (hn : 0 < n)
    (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2) (hx : |z.re| ≤ 1/4) :
    ‖star (L.value (transfer C (finRotate n) (star (weight l (-z))))) *
      L.value (transfer C (finRotate n) (weight l z)) - 1‖ ≤
        3 * (8 * exp (π*|z.im|) / n)^4 := by
  refine (L.norm_value_le (L.remainder_eigen _ _)).trans
    ((strip_inversion hn hq hl hl' (show |z.re| ≤ 1/2 by linarith)).trans ?_)
  exact mul_le_mul (by change q C - 1 ≤ 3;linarith [q_le hq]) (scale_quartic hn hx) (by positivity) (by norm_num)

end Quench.Potts.Inversion
end
