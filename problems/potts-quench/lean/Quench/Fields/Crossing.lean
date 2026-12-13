module

public import Quench.Fields.OrderTwo
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Tactic.FieldSimp

/-!
# Crossing of the two charged branches

From the gamma values of the connection matrix, the vacuum coefficient
and absence of a mixed power at the other end determine both weights.
We retain the thermal coefficient as well.
-/

@[expose] public section
noncomputable section
open Real

namespace Quench.Virasoro.Crossing

def a := Gamma (2/5) ^ 2 / (Gamma (3/5) * Gamma (1/5))
def b := Gamma (2/5) * Gamma (-2/5) / (Gamma (-1/5) * Gamma (1/5))
def p := Gamma (8/5) * Gamma (2/5) / (Gamma (6/5) * Gamma (4/5))
def q := Gamma (8/5) * Gamma (-2/5) / (Gamma (2/5) * Gamma (4/5))

def spinSquare := Gamma (3/5)^3 * Gamma (1/5) / (Gamma (2/5)^3 * Gamma (4/5))

theorem spinSquare_pos : 0 < spinSquare := by unfold spinSquare; positivity
theorem a_pos : 0 < a := by unfold a; positivity
theorem p_pos : 0 < p := by unfold p; positivity

private theorem r₁ : Gamma (-1/5) = -5 * Gamma (4/5) := by
  have h := Gamma_add_one (show (-1/5 : ℝ) ≠ 0 by norm_num)
  rw [show (-1/5 : ℝ) + 1 = 4/5 by norm_num] at h
  linarith

private theorem r₂ : Gamma (-2/5) = -5/2 * Gamma (3/5) := by
  have h := Gamma_add_one (show (-2/5 : ℝ) ≠ 0 by norm_num)
  rw [show (-2/5 : ℝ) + 1 = 3/5 by norm_num] at h
  linarith

private theorem r₃ : Gamma (6/5) = 1/5 * Gamma (1/5) := by
  convert Gamma_add_one (show (1/5 : ℝ) ≠ 0 by norm_num) using 2
  norm_num

private theorem r₄ : Gamma (8/5) = 3/5 * Gamma (3/5) := by
  convert Gamma_add_one (show (3/5 : ℝ) ≠ 0 by norm_num) using 2
  norm_num

theorem first : p = 6 * b := by
  unfold p b
  rw [r₁, r₂, r₃, r₄]
  field_simp
  ring

theorem mixed : a*q = -3*b := by
  unfold a b q
  rw [r₁, r₂, r₄]
  field_simp

theorem quotient : q = -(3/2) * a * spinSquare := by
  unfold a q spinSquare
  rw [r₂, r₄]
  field_simp

theorem trig : 2*b*(2*cos (π/5)) = 1 := by
  have t1 := Gamma_mul_Gamma_one_sub (1/5)
  have t2 := Gamma_mul_Gamma_one_sub (2/5)
  rw [show (1:ℝ)-1/5=4/5 by norm_num, show π*(1/5)=π/5 by ring] at t1
  rw [show (1:ℝ)-2/5=3/5 by norm_num, show π*(2/5)=2*(π/5) by ring] at t2
  have h1 : sin (π/5) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])).ne'
  have h2 : sin (2*(π/5)) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])).ne'
  rw [eq_div_iff h1] at t1
  rw [eq_div_iff h2, sin_two_mul] at t2
  unfold b
  rw [r₁, r₂]
  field_simp
  apply mul_right_cancel₀ h1
  linear_combination t2 - t1

theorem det : a*q - b*p = -3/2 := by
  have ht := quadratic_root_cos_pi_div_five
  have hb : 4*b*cos (π/5) = 1 := by linarith [trig]
  rw [first, mixed]
  linear_combination 6*b^2 * ht + (3*b - 6*b*cos (π/5) - 3/2) * hb

theorem unique {u v : ℝ} (vac : u*a^2 + v*p^2 = 1)
    (off : u*a*b + v*p*q = 0) :
    u = spinSquare ∧ v = 1/9 ∧ u*b^2 + v*q^2 = spinSquare/4 := by
  have hu : u*a*(-3/2) = q := by
    linear_combination q * vac - p * off - u*a * det
  have hv : v*p*(-3/2) = -b := by
    linear_combination a * off - b * vac - v*p * det
  have eu : u = spinSquare := by
    apply mul_right_cancel₀ a_pos.ne'
    linear_combination (-2/3) * hu + (-2/3) * quotient
  have ev : v = 1/9 := by
    apply mul_right_cancel₀ p_pos.ne'
    linear_combination (-2/3)*hv - first/9
  have hh : u*a^2 = 2*b := by
    linear_combination (-2/3)*a * hu - (2/3) * mixed
  refine ⟨eu, ev, ?_⟩
  rw [ev, ← eu]
  have hq : q = -(3/2) * u * a := by linarith [hu]
  rw [hq]
  have key := det
  rw [mixed, first] at key
  linear_combination u/4 * hh - u/6 * key

end Quench.Virasoro.Crossing
