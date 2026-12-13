import Gacs.DetectionIntegral

/-!
# Counting marks without a size restriction

The score at a label of count `q` is `(1+r)q + 8 h²(1-log r)/γ`.
Between marks `r` recovers towards one, and a mark halves it. The rate
of marks is `γ q`. The quadratic drift cancels the contribution from
an arbitrary skew generator of norm at most `h`.
-/

noncomputable section
open Finset Real

namespace Gacs.Detection

def price (γ h r q : ℝ) : ℝ := (1+r)*q + (8*h^2/γ)*(1-log r)

def recover (γ h r q : ℝ) : ℝ := (1-r)*q + (8*h^2/γ)*(1-1/r)

def marked (γ h r q : ℝ) : ℝ :=
  recover γ h r q + γ*q*(price γ h (r/2) q - price γ h r q)

theorem price_count {γ h r q : ℝ} (hγ : 0 < γ) (hr : 0 < r) (hu : r ≤ 1)
    (hq : 0 ≤ q) : q ≤ price γ h r q := by
  have hf : 0 ≤ 8*h^2/γ := by positivity
  have hl := log_nonpos hr.le hu
  unfold price
  nlinarith [mul_nonneg hf (show 0 ≤ 1-log r by linarith), mul_nonneg hr.le hq]

theorem price_derivative (γ h q : ℝ) (r : ℝ → ℝ) (t : ℝ) (hr : 0 < r t)
    (he : HasDerivAt r (1-r t) t) :
    HasDerivAt (fun u => price γ h (r u) q) (recover γ h (r t) q) t := by
  have h₁ := ((he.const_add 1).mul_const q).add
    (((he.log hr.ne').const_sub 1).const_mul (8*h^2/γ))
  convert h₁ using 1
  · rfl
  unfold recover
  field_simp
  ring

theorem marked_eq {γ r : ℝ} (hγ : 0 < γ) (hr : 0 < r) (h q : ℝ) :
    marked γ h r q = recover γ h r q - γ*r*q^2/2 + 8*h^2*log 2*q := by
  unfold marked price
  rw [log_div hr.ne' (by norm_num)]
  field_simp
  ring

theorem cancellation {γ r h q : ℝ} (hγ : 0 < γ) (hr : 0 < r) (hu : r ≤ 1)
    (hh : h^2 ≤ 1) (hq : 0 ≤ q) :
    marked γ h r q + γ*r*q^2/2 + 8/(γ*r)*h^2 ≤ 9*price γ h r q := by
  rw [marked_eq hγ hr]
  have hl : log r ≤ 0 := log_nonpos hr.le hu
  have hl₂ : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hl₃ : h^2*log 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left hl₂ (sq_nonneg _)).trans (by simpa using hh)
  have he : recover γ h r q + 8/(γ*r)*h^2 = (1-r)*q + 8*h^2/γ := by
    unfold recover
    field_simp
    ring
  have h₁ : (8*h^2/γ)*log r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hl
  have h₂ : 0 ≤ 8*h^2/γ := by positivity
  unfold price
  linarith [mul_le_mul_of_nonneg_right hl₃ hq, mul_nonneg hr.le hq]

theorem current {γ r : ℝ} (hγ : 0 < γ) (hr : 0 < r) (hu : r ≤ 1) (u v q : ℝ) :
    2*(1+r)*q*u*v ≤ γ*r*q^2/2*u^2 + 8/(γ*r)*v^2 := by
  have he := sq_nonneg (γ*r*q*u - 2*(1+r)*v)
  have he' := mul_le_mul_of_nonneg_right
    (show (1+r)^2 ≤ 4 by nlinarith) (sq_nonneg v)
  field_simp
  nlinarith

/-- A real representation can use two coordinates for each complex amplitude. -/
structure Generator (X : Type*) [Fintype X] where
  h : ℝ
  A : X → X → ℝ
  skew : ∀ x y, A x y = - A y x
  norm : ∀ v : X → ℝ, ∑ x, (∑ y, A x y * v y)^2 ≤ h^2 * ∑ x, v x ^ 2

namespace Generator

variable {X : Type*} [Fintype X] (g : Generator X)

def act (v : X → ℝ) (x : X) := ∑ y, g.A x y * v y

def Preserves (b : X → ℝ) : Prop := ∀ x y, g.A x y ≠ 0 → b x = b y

theorem cancel {b : X → ℝ} (hb : g.Preserves b) (v : X → ℝ) :
    ∑ x, b x * v x * g.act v x = 0 := by
  have ha : (∑ x, ∑ y, b x*v x*(g.A x y*v y)) =
      -(∑ x, ∑ y, b x*v x*(g.A x y*v y)) := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro y _
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro x _
    rw [g.skew y x]
    by_cases h : g.A x y = 0
    · simp [h]
    rw [hb _ _ h]
    ring
  simp only [act,mul_sum]
  linarith

theorem weighted_norm {b : X → ℝ} (hb : g.Preserves b) (hn : ∀ x, 0 ≤ b x)
    (v : X → ℝ) :
    ∑ x, b x * g.act v x ^ 2 ≤ g.h^2 * ∑ x, b x * v x ^ 2 := by
  have he (x) : ∑ y, g.A x y * (√(b y)*v y) = √(b x)*g.act v x := by
    rw [act, mul_sum]
    apply sum_congr rfl
    intro y _
    by_cases h : g.A x y = 0
    · simp [h]
    rw [hb _ _ h]
    ring
  have h := g.norm (fun y => √(b y)*v y)
  simp_rw [he, mul_pow, fun x => sq_sqrt (hn x)] at h
  exact h

end Generator
end Gacs.Detection
