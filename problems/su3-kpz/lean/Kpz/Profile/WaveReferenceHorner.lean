module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Integer evaluation of the even reference polynomials

Coefficients are given in increasing order in (y/3)² and in units
of 10⁻¹⁸. Clearing a power of the denominator at each Horner step
lets the kernel check the resulting inequalities on integers.
-/

@[expose] public section

namespace Kpz.Profile.UniformColour.Certificate.Reference

noncomputable def horner (t : ℝ) : List ℤ → ℝ
  | [] => 0
  | n :: ns => n + t * horner t ns

noncomputable def value (p : List ℤ) (y : ℝ) : ℝ := horner ((y/3)^2) p / 10^18

def numerator (a b : ℕ) : List ℤ → ℤ
  | [] => 0
  | n :: ns => n * ↑(b^(ns.length+1) : ℕ) + ↑a * numerator a b ns

lemma numerator_eq (a b : ℕ) (hb : 0 < b) (p : List ℤ) :
    (numerator a b p : ℝ) = horner (a / (b:ℝ)) p * (b:ℝ)^p.length := by
  have h : (b:ℝ) ≠ 0 := by positivity
  induction p with
  | nil => simp [numerator, horner]
  | cons n ns ih =>
    simp only [numerator, horner, List.length_cons, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, Nat.cast_pow, Int.cast_pow, ih]
    rw [pow_succ]
    field_simp

def check (p : List ℤ) (u v m : ℕ) : Bool :=
  let b := (3*v)^2
  let z := numerator (u^2) b p
  let s : ℤ := ↑(b^p.length)
  decide ((m:ℤ) * s ≤ z ∧ z ≤ (↑m+1) * s)

theorem enclosure {p : List ℤ} {u v m : ℕ} (hv : 0 < v) (he : check p u v m = true) :
    m / (10:ℝ)^18 ≤ value p ((u:ℝ)/v) ∧ value p ((u:ℝ)/v) ≤ (m+1) / (10:ℝ)^18 := by
  let b := (3*v)^2
  have hb : 0 < b := by unfold b; positivity
  have h : ((m:ℤ) * ↑(b^p.length) ≤ numerator (u^2) b p ∧
      numerator (u^2) b p ≤ ((m:ℤ)+1) * ↑(b^p.length)) := of_decide_eq_true he
  have h' : ((m:ℝ) * (b:ℝ)^p.length ≤ (numerator (u^2) b p : ℝ) ∧
      (numerator (u^2) b p : ℝ) ≤ ((m:ℝ)+1) * (b:ℝ)^p.length) := by exact_mod_cast h
  have heq : (↑(u^2) / (b:ℝ)) = ((u:ℝ) / v / 3)^2 := by
    unfold b
    push_cast
    rw [div_div, mul_comm (v:ℝ), div_pow]
  rw [numerator_eq _ _ hb, heq] at h'
  have h₁ : 0 < (b:ℝ)^p.length := by positivity
  exact ⟨div_le_div_of_nonneg_right (le_of_mul_le_mul_right h'.1 h₁) (by positivity),
    div_le_div_of_nonneg_right (le_of_mul_le_mul_right h'.2 h₁) (by positivity)⟩

end Kpz.Profile.UniformColour.Certificate.Reference
