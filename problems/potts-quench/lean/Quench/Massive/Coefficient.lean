module

public import Quench.Massive.Wallis

/-!
# A uniform estimate for the shifted square-root coefficients
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace Quench.Bethe.Massive

variable {n j : ℕ} {r a b : ℝ} {z c : ℂ}

theorem normalized_sq (n : ℕ) :
    normalized n ^ 2 = 4 * n^3 * (π * mag n ^ 2) := by
  simp only [normalized,mul_pow,Real.sq_sqrt pi_pos.le,Real.sq_sqrt (Nat.cast_nonneg n)]
  ring

theorem normalized_bounds (hn : 0 < n) :
    1 ≤ normalized n ∧ normalized n ≤ 1 + 1/(n:ℝ) := by
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : (0:ℝ) < n := by exact_mod_cast hn
  have hm : 0 ≤ normalized n := by
    have := mag_pos hn
    unfold normalized
    positivity
  let x : ℝ := π * mag n ^ 2
  let y : ℝ := (2*n+1) * ((2*(n:ℝ)-1)*mag n)^2
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have hh : Wallis.W n * y = 1 := by unfold y; rw [← mul_assoc,wallis_identity]
  have he : π * y = (2*n+1) * (2*(n:ℝ)-1)^2 * x := by unfold x y; ring
  have hs : normalized n ^ 2 = 4 * n^3 * x := normalized_sq _
  constructor
  · have hg := mul_le_mul_of_nonneg_right (Wallis.W_le n) hy
    rw [hh] at hg
    have ha : (2*n+1)*(2*(n:ℝ)-1)^2 ≤ 8*n^3 := by nlinarith
    have hl : 1 ≤ normalized n ^ 2 := by
      rw [hs]
      linarith [mul_le_mul_of_nonneg_right ha hx]
    nlinarith
  have hg := mul_le_mul_of_nonneg_right (Wallis.le_W n) hy
  rw [hh] at hg
  have hu : (2*(n:ℝ)+1)^2 * ((2*n-1)^2*x) ≤ 4*(n+1) := by
    field_simp at hg
    unfold x y at *
    linarith
  have hb : (n:ℝ) * ((2*n-1)^2 * x) ≤ 1 := by
    have he' : 4 * (n:ℝ) * (n+1) ≤ (2*n+1)^2 := by nlinarith
    have hw := (mul_le_mul_of_nonneg_right he' (by positivity : 0 ≤ (2*(n:ℝ)-1)^2*x)).trans hu
    apply le_of_mul_le_mul_left _ (show 0 < 4*((n:ℝ)+1) by positivity)
    linarith
  have hc : (2*(n:ℝ)-1) * normalized n ≤ 2*n := by
    have hd : ((2*(n:ℝ)-1) * normalized n)^2 ≤ (2*n)^2 := by
      rw [mul_pow,hs]
      linarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ 4*(n:ℝ)^2 by positivity)]
    nlinarith
  apply le_of_mul_le_mul_left _ (show 0 < 2*(n:ℝ)-1 by linarith)
  refine hc.trans ?_
  field_simp
  linarith

/-- The index in the numerator is shifted, while the normalization stays at `n`. -/
def shifted (n j : ℕ) := 2 * √π * n * √(n:ℝ) * mag (n+j)

@[simp] theorem shifted_zero (n : ℕ) : shifted n 0 = normalized n := rfl

theorem shifted_succ (n j : ℕ) :
    shifted n j - shifted n (j+1) = 3*shifted n j / (2*(n+j:ℝ)+2) := by
  unfold shifted
  rw [← Nat.add_assoc,mag_succ,Nat.cast_add]
  field_simp
  ring

theorem shifted_pos (hn : 0 < n) (j : ℕ) : 0 < shifted n j := by
  have := mag_pos (show 0 < n+j by omega)
  unfold shifted
  positivity

theorem shifted_le (hn : 0 < n) (j : ℕ) : shifted n j ≤ 2 := by
  induction j with
  | zero =>
    rw [shifted_zero]
    have h : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact (normalized_bounds hn).2.trans (by linarith [one_div_le_one_div_of_le one_pos h])
  | succ j ih =>
    have hh := shifted_pos hn j
    linarith [shifted_succ n j,show 0 < 3*shifted n j / (2*(n+j:ℝ)+2) by positivity]

theorem shifted_error (hn : 0 < n) (j : ℕ) :
    (n:ℝ) * |shifted n j - 1| ≤ 1 + 3*j := by
  have h₀ : (0:ℝ) < n := by exact_mod_cast hn
  induction j with
  | zero =>
    obtain ⟨hl,hu⟩ := normalized_bounds hn
    rw [shifted_zero,abs_of_nonneg (sub_nonneg.mpr hl)]
    field_simp at hu
    push_cast
    linarith
  | succ j ih =>
    have hd := shifted_succ n j
    have hp := shifted_pos hn j
    have hu : (n:ℝ)*|shifted n j - shifted n (j+1)| ≤ 3 := by
      rw [hd,abs_of_pos (by positivity)]
      field_simp
      nlinarith [shifted_le hn j]
    push_cast
    rw [abs_sub_comm] at hu
    linarith [mul_le_mul_of_nonneg_left (abs_sub_le (shifted n (j+1)) (shifted n j) 1) h₀.le]

end Quench.Bethe.Massive
end
