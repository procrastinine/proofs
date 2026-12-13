module

public import Squeezing.WaveQuantumSmooth

@[expose] public section

/-!
# A product rule with an explicit count of occupation shifts
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {A B : Mode E} {ψ : ℕ → E} {r n m l q : ℕ} {R D c d : ℝ}

def amplitude (R : ℝ) := 2*Real.sqrt R

theorem amplitude_nonneg (R : ℝ) : 0 ≤ amplitude R := by unfold amplitude; positivity

theorem amplitude_sq (hR : 0 < R) : amplitude R ^ 2 = 4*R := by
  rw [amplitude,mul_pow,Real.sq_sqrt hR.le]
  ring

/-- The degree bounds the number of factors in each word. The cost
bounds its action on a low-occupation interval, with q differences
still available. Linear combinations pay the sum of the costs. -/
inductive Form (R D : ℝ) (q : ℕ) : ℕ → ℝ → Mode E → Prop
  | zero : Form R D q 0 0 0
  | one : Form R D q 0 1 1
  | basic (b : Bool) : Form R D q 1 (amplitude R) (letter b)
  | weight {f : Weight} {c : ℝ} (h : Smooth R D q c f) : Form R D q 1 c (diag f)
  | scale {A : Mode E} {n : ℕ} {c : ℝ} (z : ℂ) (h : Form R D q n c A) : Form R D q n (‖z‖*c) (z • A)
  | add {A B : Mode E} {n : ℕ} {c d : ℝ} (h : Form R D q n c A) (g : Form R D q n d B) :
      Form R D q n (c+d) (A+B)
  | mul {A B : Mode E} {n m : ℕ} {c d : ℝ} (h : Form R D q n c A) (g : Form R D q m d B) :
      Form R D q (n+m) (c*d) (A*B)
  | grow {A : Mode E} {n m : ℕ} {c d : ℝ} (h : Form R D q n c A) (hn : n ≤ m) (hc : c ≤ d) :
      Form R D q m d A

theorem Form.positive (h : Form R D q n c A) : 0 ≤ c := by
  induction h with
  | zero => exact le_rfl
  | one => exact zero_le_one
  | basic => exact amplitude_nonneg _
  | weight h => exact h.positive
  | scale _ _ ih => exact mul_nonneg (norm_nonneg _) ih
  | add _ _ ih ig => exact add_nonneg ih ig
  | mul _ _ ih ig => exact mul_nonneg ih ig
  | grow _ _ hh ih => exact ih.trans hh

theorem Form.forget (h : Form R D (q+1) n c A) : Form R D q n c A := by
  induction h with
  | zero => exact .zero
  | one => exact .one
  | basic b => exact .basic b
  | weight h => exact .weight h.forget
  | scale z _ ih => exact .scale z ih
  | add _ _ ih ig => exact ih.add ig
  | mul _ _ ih ig => exact ih.mul ig
  | grow _ hn hc ih => exact ih.grow hn hc

theorem Form.zero_le (n : ℕ) (hc : 0 ≤ c) : Form R D q n c (0 : Mode E) :=
  Form.zero.grow (Nat.zero_le _) hc

theorem Form.neg (h : Form R D q n c A) : Form R D q n c (-A) := by
  rw [show -A = (-1:ℂ) • A by
    apply LinearMap.ext
    intro v
    simp]
  simpa only [norm_neg,norm_one,one_mul] using h.scale (-1)

theorem Form.canonical (h : 1 ≤ amplitude R*(amplitude R*D)) (a b : Bool) :
    Form R D q (1+1) (1*amplitude R*(amplitude R*D))
      (bracket (letter a : Mode E) (letter b)) := by
  rw [one_mul]
  have hp := zero_le_one.trans h
  cases a <;> cases b
  · rw [bracket,sub_self]
    exact .zero_le _ hp
  · rw [letter,letter,ccr]
    exact Form.one.grow (by omega) h
  · rw [letter,letter,show bracket (up : Mode E) down = -1 by
      rw [←ccr,bracket,bracket,neg_sub]]
    exact (Form.one.grow (by omega) h).neg
  rw [bracket,sub_self]
  exact .zero_le _ hp

theorem Form.difference (h : Form R D (q+1) n c A) (hd : 0 ≤ D)
    (hp : 1 ≤ amplitude R*(amplitude R*D)) (a : Bool) :
    Form R D q (n+1) (n*c*(amplitude R*D)) (bracket (letter a) A) := by
  induction h with
  | zero =>
    simp only [bracket,mul_zero,zero_mul,sub_self]
    exact .zero_le _ (by simp)
  | one =>
    simp only [bracket,mul_one,one_mul,sub_self]
    exact .zero_le _ (by simp)
  | basic b =>
    rw [Nat.cast_one]
    exact Form.canonical hp a b
  | @weight f c h =>
    rw [Nat.cast_one,one_mul,show c*(amplitude R*D) = c*D*amplitude R by ring]
    cases a
    · rw [letter,down_diag]
      exact (Form.weight (h.forward hd)).mul (Form.basic false)
    rw [letter,up_diag]
    exact (Form.weight (h.backward hd)).mul (Form.basic true)
  | scale z _ ih =>
    rw [bracket_smul]
    exact (ih.scale z).grow le_rfl (le_of_eq (by ring))
  | add _ _ ih ig =>
    rw [bracket_add]
    exact (ih.add ig).grow le_rfl (le_of_eq (by ring))
  | mul h g ih ig =>
    rw [bracket_mul,Nat.cast_add]
    exact (((ih.mul g.forget).grow (by omega) le_rfl).add
      ((h.forget.mul ig).grow (by omega) le_rfl)).grow le_rfl (le_of_eq (by ring))
  | grow h hn hc ih =>
    exact ih.grow (by omega) (mul_le_mul_of_nonneg_right
      (mul_le_mul (by exact_mod_cast hn) hc h.positive (Nat.cast_nonneg _))
      (mul_nonneg (amplitude_nonneg _) hd))

end Squeezing.WaveQuantum
