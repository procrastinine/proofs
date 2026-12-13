module

public import Quench.Three.Dilation.Shift

/-!
# Inversion of the two complex temperatures

Write the two temperature variables in the right half-plane. On the
physical slice they are conjugate. Inverting one of them adds half
its principal logarithm to the logarithm of the circumference.
Three steps of inversion followed by translation return to the
initial temperature with a fixed imaginary increment.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic.Dilation

open Complex
open scoped Real ComplexConjugate

def turn (z : ℂ) := z⁻¹ - I

variable {z : ℂ}

theorem inverse_pos (hz : 0 < z.re) : 0 < z⁻¹.re := by
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  rw [inv_re]
  exact div_pos hz (normSq_pos.mpr hn)

theorem turn_pos (hz : 0 < z.re) : 0 < (turn z).re := by
  rw [turn,sub_re,I_re,sub_zero]
  exact inverse_pos hz

theorem invert_log (hz : 0 < z.re) : log z⁻¹ = -log z :=
  log_inv z (arg_lt_pi_iff.mpr (.inl hz.le)).ne

theorem conjugate_log (hz : 0 < z.re) : log (conj z) = conj (log z) :=
  log_conj _ (arg_lt_pi_iff.mpr (.inl hz.le)).ne

theorem turn_mul (hz : 0 < z.re) : z * turn z = 1-I*z := by
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  rw [turn,mul_sub,mul_inv_cancel₀ hn,mul_comm z]

theorem second_turn (hz : 0 < z.re) : turn (turn z) = -I * (z * turn z)⁻¹ := by
  have hn : turn z ≠ 0 := by
    have hp := turn_pos hz
    intro h
    simp [h] at hp
  have hz' : z ≠ 0 := by rintro rfl; simp at hz
  apply mul_right_cancel₀ (mul_ne_zero hz' hn)
  rw [mul_assoc (-I),inv_mul_cancel₀ (mul_ne_zero hz' hn),mul_one,turn,sub_mul,
    mul_comm z,inv_mul_cancel_left₀ hn,mul_comm _ z,turn_mul hz]
  rw [mul_sub,mul_one,← mul_assoc I I,I_mul_I]
  ring

theorem third_turn (hz : 0 < z.re) : turn (turn (turn z)) = z := by
  rw [turn,second_turn hz,mul_inv,inv_inv,inv_neg,inv_I,neg_neg,turn_mul hz,
    mul_sub,← mul_assoc I I,I_mul_I]
  ring

theorem turn_log (hz : 0 < z.re) :
    log z + log (turn z) + log (turn (turn z)) = -(π/2) * I := by
  have hp := turn_pos hz
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  have hn' : turn z ≠ 0 := by intro h; simp [h] at hp
  have h₁ := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (.inl hz))
  have h₂ := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (.inl hp))
  have h₃ : arg z + arg (turn z) ∈ Set.Ioc (-π) π :=
    ⟨by linarith,by linarith⟩
  let a := z * turn z
  have ha : a ≠ 0 := mul_ne_zero hn hn'
  have hi : a.im < 0 := by simp [a,turn_mul hz,mul_im,hz]
  have hi' : 0 < a⁻¹.im := by rw [inv_im]; exact div_pos (neg_pos.mpr hi) (normSq_pos.mpr ha)
  have h₄ : (-I).arg + a⁻¹.arg ∈ Set.Ioc (-π) π := by
    rw [arg_neg_I]
    have h := arg_nonneg_iff.mpr hi'.le
    have h' := arg_le_pi a⁻¹
    constructor <;> linarith [Real.pi_pos]
  rw [← log_mul hn hn' h₃,second_turn hz,log_mul (neg_ne_zero.mpr I_ne_zero)
    (inv_ne_zero ha) h₄,log_inv a (arg_lt_pi_iff.mpr (.inr hi.ne)).ne,log_neg_I]
  unfold a
  ring

end Quench.Potts.Three.Magnetic.Dilation
