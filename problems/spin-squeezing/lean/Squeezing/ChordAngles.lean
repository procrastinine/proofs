module

public import Squeezing.PhaseArithmetic
public import Squeezing.FifthOrder
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

/-!
# Lifting a short chord to its angle

The phase can wind an arbitrary number of times before readout. We use
principal half angles only after an integer identity has been passed to
the unit circle.
-/

noncomputable section
namespace Squeezing.ChargeWave
open Real

def angle (s : ℝ) := (phase s).arg / 2

theorem angle_phase (s : ℝ) : phase (2*angle s) = phase s := by
  have h := Complex.norm_mul_exp_arg_mul_I (phase s)
  rw [norm_phase,Complex.ofReal_one,one_mul] at h
  unfold angle
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)]
  exact (congrArg Complex.exp (mul_comm _ _)).trans h

theorem dist_formula (x : ℝ) : distance x = |2*Real.sin (x/2)| :=
  Complex.norm_exp_I_mul_ofReal_sub_one _

theorem abs_angle (s : ℝ) : |angle s| = Real.arcsin (distance s / 2) := by
  have h0 : -(π/2) ≤ angle s := by
    unfold angle
    linarith only [Complex.neg_pi_lt_arg (phase s)]
  have h1 : angle s ≤ π/2 := div_le_div_of_nonneg_right (Complex.arg_le_pi _) (by norm_num)
  have h : distance s = |2*Real.sin (angle s)| := by
    rw [show distance s = distance (2*angle s) by unfold distance; rw [angle_phase],
      dist_formula,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)]
  rw [h,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)]
  rcases le_total 0 (Real.sin (angle s)) with hs|hs
  · rw [abs_of_nonneg hs,Real.arcsin_sin h0 h1]
    apply abs_of_nonneg
    rw [←Real.arcsin_sin h0 h1]
    exact Real.arcsin_nonneg.mpr hs
  · rw [abs_of_nonpos hs,Real.arcsin_neg,Real.arcsin_sin h0 h1]
    apply abs_of_nonpos
    rw [←Real.arcsin_sin h0 h1]
    exact Real.arcsin_nonpos.mpr hs

theorem phase_mul_nat (j : ℕ) (s : ℝ) : phase (j*s) = (phase s)^j := by
  unfold phase
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,mul_left_comm,Complex.exp_nat_mul]

theorem angle_eq_zero {a : ℝ} (h : phase (2*a)=1) (ha : |a| ≤ 1) : a = 0 := by
  have hh : distance (2*a) = 0 := by simp [distance,h]
  rw [dist_formula,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0),abs_eq_zero,
    mul_eq_zero] at hh
  have hs := hh.resolve_left (by norm_num)
  have h₁ : -(π/2) ≤ a := by linarith [Real.pi_gt_three,(abs_le.mp ha).1]
  have h₂ : a ≤ π/2 := by linarith [Real.pi_gt_three,(abs_le.mp ha).2]
  rw [←Real.arcsin_sin h₁ h₂,hs,Real.arcsin_zero]

theorem lift_relation {a b c : ℝ} (h : c+10*a=5*b)
    (hs : |angle c + 10*angle a - 5*angle b| ≤ 1) :
    angle c + 10*angle a = 5*angle b := by
  have hr (n : ℕ) (x : ℝ) : phase (2*(n*angle x)) = phase (n*x) := by
    rw [mul_left_comm,phase_mul_nat,angle_phase,phase_mul_nat]
  have hr₁ := hr 10 a
  have hr₂ := hr 5 b
  norm_num only [Nat.cast_ofNat] at hr₁ hr₂
  have hh : phase (2*(angle c + 10*angle a)) = phase (2*(5*angle b)) := by
    rw [mul_add,phase_add,angle_phase,hr₁,hr₂,←phase_add,h]
  apply sub_eq_zero.mp
  apply angle_eq_zero _ hs
  rw [mul_sub]
  have hn : phase (2*(5*angle b)) ≠ 0 := Complex.exp_ne_zero _
  apply mul_right_cancel₀ hn
  rw [←phase_add,sub_add_cancel,one_mul,hh]

end Squeezing.ChargeWave
