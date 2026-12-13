module

public import Quench.Potts.Torus.SquareVacuum

/-!
# Accumulating the cost of successively shortening two periods

If the logarithm of the one-step vacuum value is asymptotic to d/n,
each fixed power strictly above 2d absorbs the successive losses in
both directions. A finite initial interval has a separate bounded
factor.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Shortening

open Real Filter Topology

variable {v : ℕ → ℝ} {d p ζ : ℝ} {n m : ℕ}

theorem increment (h : Tendsto (fun n : ℕ => n * log (v n)) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => (n+1:ℕ) * (log (v (n+1)) + log (v n))) atTop (𝓝 (2*d)) := by
  have hs := h.comp (tendsto_add_atTop_nat 1)
  have ht : Tendsto (fun n : ℕ => log (v n)) atTop (𝓝 0) := by
    refine (h.div_atTop tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [mul_div_cancel_left₀ _ (by positivity)]
  have he := hs.add (h.add ht)
  rw [add_zero,← two_mul] at he
  refine he.congr fun n => ?_
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  ring

theorem log_step (hn : 0 < n) :
    1 ≤ (n+1:ℕ) * (log (n+1:ℕ) - log (n:ℝ)) := by
  have he := log_le_sub_one_of_pos (show (0:ℝ) < n / (n+1:ℕ) by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at he
  have ht := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (n+1))
  rw [mul_sub _ (_ / _), mul_div_cancel₀ _ (by positivity)] at ht
  push_cast at *
  linarith

def envelope (p ζ : ℝ) (k n : ℕ) :=
  exp (2*p * (min n k:ℕ) + ζ * log (n:ℝ))

theorem envelope_pos (p ζ : ℝ) (k n : ℕ) : 0 < envelope p ζ k n := exp_pos _

theorem envelope_step (_hp : 0 ≤ p) (hz : 0 ≤ ζ) (hd : 2*d < ζ)
    (hv : ∀ n, 0 < v n) (hu : ∀ n, 0 < n → v n ≤ exp p)
    (h : Tendsto (fun n : ℕ => n * log (v n)) atTop (𝓝 d)) :
    ∃ k : ℕ, ∀ n : ℕ, 0 < n →
      v (n+1) * v n * envelope p ζ k n ≤ envelope p ζ k (n+1) := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 ((increment h).eventually (gt_mem_nhds hd))
  refine ⟨k,fun n hn => ?_⟩
  unfold envelope
  rw [← Real.log_le_log_iff (mul_pos (mul_pos (hv _) (hv _)) (exp_pos _)) (exp_pos _),
    Real.log_mul (mul_pos (hv _) (hv _)).ne' (exp_pos _).ne',
    Real.log_mul (hv _).ne' (hv _).ne', log_exp, log_exp]
  rcases le_or_gt k n with hne|hne
  · rw [min_eq_right hne, min_eq_right (Nat.le_succ_of_le hne)]
    have h₁ := (hk n hne).le.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (log_step hn) hz)
    have h₂ : log (v (n+1)) + log (v n) ≤ ζ * (log (n+1:ℕ) - log (n:ℝ)) := by
      rw [← mul_le_mul_iff_right₀ (show 0 < ((n+1:ℕ):ℝ) by positivity),mul_left_comm]
      exact h₁
    linarith
  · rw [min_eq_left hne.le, min_eq_left hne]
    have h₁ := Real.log_le_log (hv n) (hu n hn)
    have h₂ := Real.log_le_log (hv (n+1)) (hu (n+1) (by omega))
    rw [log_exp] at h₁ h₂
    have h₃ := Real.log_le_log (show 0 < (n:ℝ) by positivity)
      (show (n:ℝ) ≤ (n+1:ℕ) by exact_mod_cast Nat.le_succ n)
    push_cast at *
    linarith [mul_le_mul_of_nonneg_left h₃ hz]

theorem envelope_ratio (hp : 0 ≤ p) (ζ : ℝ) (k : ℕ) (hm : 0 < m) (hn : 0 < n) :
    envelope p ζ k n / envelope p ζ k m ≤ exp (2*p*k) * ((n:ℝ)/m)^ζ := by
  rw [envelope, envelope, ← exp_sub, rpow_def_of_pos (by positivity),
    Real.log_div (by positivity) (by positivity),← exp_add, exp_le_exp]
  have hu := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr (min_le_right n k))
    (show 0 ≤ 2*p by positivity)
  linarith [show 0 ≤ (2*p:ℝ) * (min m k:ℕ) by positivity]

theorem power_bound (hp : 0 ≤ p) (hz : 0 ≤ ζ) (hd : 2*d < ζ)
    (hv : ∀ n, 0 < v n) (hu : ∀ n, 0 < n → v n ≤ exp p)
    (h : Tendsto (fun n : ℕ => n * log (v n)) atTop (𝓝 d)) :
    ∃ W : ℝ, 0 < W ∧ ∀ m n : ℕ, 0 < m → m ≤ n → ∀ f : ℕ → ℝ, 0 ≤ f m →
      (∀ k : ℕ, m ≤ k → f (k+1) ≤ (v (k+1)*v k)*f k) →
      f n ≤ W * ((n:ℝ)/m)^ζ * f m := by
  obtain ⟨k,hk⟩ := envelope_step hp hz hd hv hu h
  refine ⟨_, exp_pos (2*p*k),fun m n hm hmn f hf hs => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (envelope_ratio hp ζ k hm (hm.trans_le hmn)) hf)
  rw [div_mul_eq_mul_div, le_div_iff₀ (envelope_pos _ _ _ _)]
  induction n, hmn using Nat.le_induction with
  | base => exact le_of_eq (mul_comm _ _)
  | succ n hn ih =>
    calc
      _ ≤ (v (n+1) * v n * f n) * envelope p ζ k m :=
        mul_le_mul_of_nonneg_right (hs n hn) (envelope_pos _ _ _ _).le
      _ = (v (n+1) * v n) * (f n * envelope p ζ k m) := mul_assoc _ _ _
      _ ≤ (v (n+1) * v n) * (envelope p ζ k n * f m) :=
        mul_le_mul_of_nonneg_left ih (mul_pos (hv _) (hv _)).le
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hk n (hm.trans_le hn)) hf

end Quench.Potts.Shortening
