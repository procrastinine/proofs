import Kpz.YangianCorrected.Bandwidth

/-!
# Interchange at unequal rapidities

The spin sectors of two registers of widths `s ≥ 2t` have spins
`(s−t)/2, …, (s+t)/2`. The ordinary rational interchange has consecutive
eigenvalue ratios corresponding to half the difference of consecutive
Casimir eigenvalues. On a complex disc this gives an exponential bound
in the same difference, which the spin symmetry controls.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Doublet
open Finset Metric

def totalSpin (d : ℝ) (i : ℕ) := d/2 + i

def totalCas (d : ℝ) (i : ℕ) := totalSpin d i * (totalSpin d i + 1)

def shift (d : ℝ) (a : ℂ) (i : ℕ) := a * Complex.I * (totalSpin d (i+1) : ℂ)

def step (d : ℝ) (a : ℂ) (i : ℕ) := ((d:ℂ) + shift d a i) / ((d:ℂ) - shift d a i)

def phase (d : ℝ) (a : ℂ) (i : ℕ) := ∏ j ∈ range i, step d a j

variable {d : ℝ} {a : ℂ} {t i j : ℕ}

private theorem shift_small (hd : 0 < d) (ht : (t:ℝ) ≤ d) (ha : ‖a‖ ≤ 1/4) (hi : i < t) :
    ‖shift d a i‖ ≤ d/2 := by
  have he : ((i+1:ℕ):ℝ) ≤ t := by exact_mod_cast hi
  rw [shift,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ totalSpin d (i+1) by unfold totalSpin; positivity)]
  unfold totalSpin
  linarith [mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ d/2+((i+1:ℕ):ℝ))]

private theorem shift_ne (hd : 0 < d) (ht : (t:ℝ) ≤ d) (ha : ‖a‖ ≤ 1/4) (hi : i < t) :
    (d:ℂ) - shift d a i ≠ 0 := by
  intro h
  have he := shift_small hd ht ha hi
  rw [← sub_eq_zero.mp h,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd] at he
  linarith

private theorem norm_step (hd : 0 < d) (ht : (t:ℝ) ≤ d) (ha : ‖a‖ ≤ 1/4) (hi : i < t) :
    ‖step d a i‖ ≤ Real.exp (2 * ‖a‖ / d * (totalCas d (i+1) - totalCas d i)) := by
  have hs := shift_small hd ht ha hi
  have h₁ := norm_sub_norm_le (d:ℂ) (shift d a i)
  have h₂ := norm_add_le (d:ℂ) (shift d a i)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd] at h₁ h₂
  have h₃ : d/2 ≤ ‖(d:ℂ) - shift d a i‖ := by linarith
  have he : 2 * ‖a‖ / d * (totalCas d (i+1) - totalCas d i) =
      4 * ‖shift d a i‖ / d := by
    rw [shift,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ totalSpin d (i+1) by unfold totalSpin; positivity)]
    simp only [totalCas,totalSpin,Nat.cast_add_one]
    ring
  rw [he,step,norm_div]
  apply le_trans _ (Real.add_one_le_exp _)
  rw [div_le_iff₀ (by linarith : 0 < ‖(d:ℂ) - shift d a i‖),add_mul,one_mul,
    div_mul_eq_mul_div]
  have h₄ : 2 * ‖shift d a i‖ ≤ 4 * ‖shift d a i‖ * ‖(d:ℂ)-shift d a i‖ / d := by
    rw [le_div_iff₀ hd]
    linarith [mul_le_mul_of_nonneg_left h₃ (norm_nonneg (shift d a i))]
  linarith

theorem phase_neg (hd : 0 < d) (ht : (t:ℝ) ≤ d) (ha : ‖a‖ ≤ 1/4) (hi : i ≤ t) :
    phase d a i * phase d (-a) i = 1 := by
  rw [phase,phase,← prod_mul_distrib]
  apply prod_eq_one
  intro k hk
  have hk' := lt_of_lt_of_le (mem_range.mp hk) hi
  have hm : shift d (-a) k = -shift d a k := by simp [shift]
  have hp := shift_ne hd ht (show ‖-a‖ ≤ 1/4 by simpa only [norm_neg] using ha) hk'
  rw [hm,sub_neg_eq_add] at hp
  rw [step,step,hm,← sub_eq_add_neg,sub_neg_eq_add]
  field_simp [shift_ne hd ht ha hk']

theorem differentiable_phase (hd : 0 < d) (ht : (t:ℝ) ≤ d) (hi : i ≤ t) :
    DifferentiableOn ℂ (fun z => phase d z i) (ball 0 (1/4)) := by
  induction i with
  | zero => simp [phase]
  | succ k ih =>
    simp only [phase,prod_range_succ]
    apply DifferentiableOn.mul (ih (by omega))
    intro z hz
    rw [mem_ball,dist_zero_right] at hz
    have hn := shift_ne hd ht hz.le (show k < t by omega)
    unfold step
    have h₁ : DifferentiableAt ℂ (fun y => (d:ℂ)+shift d y k) z := by unfold shift; fun_prop
    have h₂ : DifferentiableAt ℂ (fun y => (d:ℂ)-shift d y k) z := by unfold shift; fun_prop
    exact (h₁.div h₂ hn).differentiableWithinAt

private theorem phase_oriented (hd : 0 < d) (ht : (t:ℝ) ≤ d) (ha : ‖a‖ ≤ 1/4)
    (hji : j ≤ i) (hi : i ≤ t) :
    ‖phase d a i * phase d (-a) j‖ ≤ Real.exp (2 * ‖a‖ / d * (totalCas d i - totalCas d j)) := by
  induction i, hji using Nat.le_induction with
  | base => rw [phase_neg hd ht ha hi, norm_one, sub_self,mul_zero,Real.exp_zero]
  | succ i hji ih =>
    rw [show phase d a (i+1) = phase d a i * step d a i by rw [phase,phase,prod_range_succ],
      mul_right_comm,norm_mul]
    exact (mul_le_mul (ih (by omega)) (norm_step hd ht ha (show i < t by omega))
      (by positivity) (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; congr 1; ring)

theorem phase_difference (hd : 0 < d) (ht : (t:ℝ) ≤ d) (ha : ‖a‖ ≤ 1/4)
    (hi : i ≤ t) (hj : j ≤ t) :
    ‖phase d a i * phase d (-a) j‖ ≤ Real.exp (2 * ‖a‖ / d * |totalCas d i - totalCas d j|) := by
  rcases le_total j i with he|he
  · exact (phase_oriented hd ht ha he hi).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)))
  · have hw := phase_oriented hd ht (a:=-a) (by rwa [norm_neg]) he hj
    rw [neg_neg,norm_neg,mul_comm (phase ..)] at hw
    rw [abs_sub_comm]
    exact hw.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)))

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {I : Type*} [Fintype I]

def intertwiner (P : Fin (t+1) → A) (d : ℝ) (z : ℂ) :=
  ∑ i : Fin (t+1), phase d z i • P i

theorem differentiable_intertwiner (P : Fin (t+1) → A) (hd : 0 < d) (ht : (t:ℝ) ≤ d) :
    DifferentiableOn ℂ (intertwiner P d) (ball 0 (1/4)) := by
  unfold intertwiner
  exact DifferentiableOn.fun_sum (fun i _ =>
    (differentiable_phase hd ht (Nat.le_of_lt_succ i.isLt)).smul_const (P i))

/-- Here `d = s−t` and `t` is the smaller width. The Casimir numbers
index the sectors of the product of the two symmetric powers. -/
theorem rational_bound (hd : 0 < d) (ht : (t:ℝ) ≤ d) (ha : ‖a‖ ≤ 1/4)
    {T Q : I → A} (hT : ∀ i, ‖T i‖ ≤ 2*d) {P : Fin (t+1) → A}
    (hr : ∀ i, casimir T * P i = (totalCas d i : ℂ) • P i)
    (hl : ∀ i, P i * casimir T = (totalCas d i : ℂ) • P i)
    (hp : ∀ i j, Commute (T j + Q j) (P i))
    (hn : ∀ i, ‖P i‖ ≤ 1)
    {X : A} (hx : ∀ j, Commute (T j + Q j) X) :
    ‖intertwiner P d a * X * intertwiner P d (-a)‖ ≤
      ((t:ℝ)+1)^2 * Real.exp (4 * ∑ j, ‖Q j‖) * ‖X‖ := by
  have hz (i j : Fin (t+1)) := phase_difference hd ht ha
    (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
  have he := conjugation_bound (C := fun i : Fin (t+1) => totalCas d i) hr hl hp hn hx
    (z:=fun i => phase d a i) (w:=fun i => phase d (-a) i) (B:=2*‖a‖/d) (by positivity) hz
  rw [Fintype.card_fin,Nat.cast_add_one] at he
  apply he.trans
  have hq : ∑ j, ‖T j‖ * ‖Q j‖ ≤ 2*d * ∑ j, ‖Q j‖ := by
    rw [mul_sum]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hT j) (norm_nonneg _)
  have hq₀ : 0 ≤ ∑ j, ‖Q j‖ := sum_nonneg (fun _ _ => norm_nonneg _)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ?_) (by positivity)) (norm_nonneg _)
  calc
    _ ≤ 2 * (1/4) / d * (4 * (2*d * ∑ j, ‖Q j‖)) := by
      exact mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha
        (by norm_num)) hd.le) (mul_le_mul_of_nonneg_left hq (by norm_num))
          (by positivity) (by positivity)
    _ = _ := by field_simp; ring

end Doublet
end Kpz.Yangian.Corrected
