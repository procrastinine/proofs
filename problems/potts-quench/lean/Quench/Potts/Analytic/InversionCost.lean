module

public import Quench.Potts.Analytic.StripInversion
public import Quench.Potts.RowLineNorm
public import Quench.Potts.RowImaginary

/-!
# Cost of inversion on the imaginary axis

A rational function of the hyperbolic sine majorizes the error of every
eigenvalue. It permits a holomorphic correction with an explicit derivative
and no integration over the boundary.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Inversion

open Real Matrix
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {l t : ℝ} {z : ℂ}

theorem power_loss (ht : 0 ≤ t) (ht' : t ≤ 1) (n : ℕ) :
    n * (1-t^2) * t^n ≤ t*(1-t^(2*n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := mul_nonneg (mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht'))
      (sub_nonneg.mpr (pow_le_one₀ ht ht' (n := n))))
        (sub_nonneg.mpr (pow_le_one₀ ht ht' (n := n+1)))
    rw [Nat.cast_succ]
    linear_combination t * ih + he

theorem scale_imag (hz : z.re = 0) :
    ‖scale z‖ = |sinh (π/2*z.im)| / cosh (π/2*z.im) := by
  let w := ((π/2 : ℝ) : ℂ)*z
  have hr : w.re = 0 := by simp [w,hz]
  have hi : w.im = π/2*z.im := by simp [w]
  have hs : ‖Complex.sin w‖ = |sinh w.im| := by
    apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
    simp [sin_norm, hr]
  have hc : ‖Complex.cos w‖ = cosh w.im := by
    apply (sq_eq_sq₀ (norm_nonneg _) (cosh_pos _).le).mp
    rw [cos_norm, hr, cos_zero, one_pow, cosh_sq, add_comm]
  change ‖Complex.sin w / Complex.cos w‖ = _
  rw [norm_div, hs, hc, hi]

theorem scale_sinh (hz : z.re = 0) :
    ‖scale z‖ ≤ 1 ∧ (1-‖scale z‖^2) * |sinh (π*z.im)| = 2*‖scale z‖ := by
  let y := π/2*z.im
  have h := cosh_pos y
  rw [scale_imag hz, show π*z.im = 2*y by unfold y; ring, sinh_two_mul, abs_mul, abs_mul,
    abs_of_pos h, abs_of_pos (two_pos (α := ℝ))]
  change |sinh y| / cosh y ≤ 1 ∧ _ = _
  constructor
  · rw [div_le_one h]
    apply (sq_le_sq₀ (abs_nonneg _) h.le).mp
    rw [sq_abs, cosh_sq]
    linarith
  · change (1-(|sinh y| / cosh y)^2) * (2 * |sinh y| * cosh y) = 2 * (|sinh y|/cosh y)
    field_simp
    rw [sq_abs]
    linear_combination |sinh y| * cosh_sq y

theorem scale_budget (hn : 0 < n) (hz : z.re = 0) :
    ‖scale z‖^(2*n) ≤ sinh (π*z.im)^2 / ((2*(n:ℝ))^2 + sinh (π*z.im)^2) := by
  let t := ‖scale z‖
  let w := |sinh (π*z.im)|
  have hw : 0 ≤ w := abs_nonneg _
  have ht : 0 ≤ t := norm_nonneg _
  obtain ⟨ht₁, he⟩ := scale_sinh hz
  change t ≤ 1 at ht₁
  change (1-t^2)*w = 2*t at he
  have h : 2 * n * t^n ≤ w * (1-t^(2*n)) := by
    rcases ht.eq_or_lt with h₀|h₀
    · rw [← h₀, zero_pow hn.ne', zero_pow (by omega : 2*n ≠ 0), mul_zero,sub_zero,mul_one]
      exact hw
    apply le_of_mul_le_mul_left _ h₀
    calc
      _ = w * (n * (1-t^2) * t^n) := by linear_combination -(n:ℝ)*t^n*he
      _ ≤ w * (t * (1-t^(2*n))) := mul_le_mul_of_nonneg_left (power_loss ht ht₁ n) hw
      _ = _ := by ring
  rw [← sq_abs (sinh (π*z.im)), le_div_iff₀ (by positivity)]
  have h₁ := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, ← pow_mul, mul_comm n 2, mul_pow w] at h₁
  have h₂ : (1-t^(2*n))^2 ≤ 1-t^(2*n) :=
    pow_le_of_le_one (sub_nonneg.mpr (pow_le_one₀ ht ht₁)) (sub_le_self _ (by positivity))
      (by norm_num)
  change t^(2*n)*((2*n:ℝ)^2 + w^2) ≤ w^2
  linarith [h₁.trans (mul_le_mul_of_nonneg_left h₂ (sq_nonneg w))]

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]

omit [DecidableEq C] in
theorem one_le_q : 1 ≤ q C := by unfold q; exact_mod_cast Fintype.card_pos

theorem imaginary_bound (L : RowLine C (finRotate n)) (hn : 0 < n)
    (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2) (hz : z.re = 0) :
    |‖L.value (transfer C (finRotate n) (weight l z))‖^2 - 1| ≤
      (q C - 1) * ‖scale z‖^(2*n) := by
  have he := L.norm_value_le (L.imaginary_eigen l hz)
  have hm : z ∈ strip := by simp [strip, hz]
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at he
  exact he.trans (strip_inversion hn hq hl hl' hm)

theorem imaginary_cost (L : RowLine C (finRotate n)) (hn : 0 < n)
    (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2) (hz : z.re = 0) :
    ‖L.value (transfer C (finRotate n) (weight l z))‖ ≤
      exp ((q C-1)/2 * (sinh (π*z.im)^2 / ((2*(n:ℝ))^2 + sinh (π*z.im)^2))) := by
  have hb := (le_abs_self _).trans (imaginary_bound L hn hq hl hl' hz)
  have hh := hb.trans (mul_le_mul_of_nonneg_left (scale_budget hn hz)
    (sub_nonneg.mpr (one_le_q (C := C))))
  apply (sq_le_sq₀ (norm_nonneg _) (exp_pos _).le).mp
  rw [← exp_nat_mul]
  refine le_trans ?_ (add_one_le_exp _)
  push_cast
  linarith
end Quench.Potts.Inversion
end
