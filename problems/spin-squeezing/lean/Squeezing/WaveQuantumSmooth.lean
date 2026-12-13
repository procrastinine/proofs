module

public import Squeezing.WaveQuantumLadder

@[expose] public section

/-!
# A finite difference calculus for diagonal factors
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset


/-- Bounds for orders up to q, with q spare lattice sites for shifts. -/
structure Smooth (R D : ℝ) (q : ℕ) (c : ℝ) (f : Weight) : Prop where
  positive : 0 ≤ c
  differences : ∀ l ≤ q, ∀ i : ℤ, |(i:ℝ)| ≤ 4*R+q → |diff l f i| ≤ c*D^l

variable {R D c s : ℝ} {q m k : ℕ} {f : Weight}

theorem Smooth.forget (h : Smooth R D (q+1) c f) : Smooth R D q c f := by
  refine ⟨h.positive,fun l hl i hi => h.differences _ (by omega) _ ?_⟩
  push_cast
  linarith only [hi]

theorem Smooth.value (h : Smooth R D q c f) {i : ℕ} (hi : (i:ℝ) ≤ 4*R) :
    |f i| ≤ c := by
  have ht : |((i:ℤ):ℝ)| ≤ 4*R+q := by
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact hi.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  simpa only [diff_zero,pow_zero,mul_one] using h.differences 0 (Nat.zero_le _) _ ht

theorem Smooth.forward (h : Smooth R D (q+1) c f) (hd : 0 ≤ D) :
    Smooth R D q (c*D) (jump f) := by
  refine ⟨mul_nonneg h.positive hd,?_⟩
  intro l hl i hi
  rw [diff_jump,show jump (diff l f) = diff (l+1) f from rfl,mul_assoc,←pow_succ']
  apply h.differences _ (by omega)
  push_cast
  linarith only [hi]

theorem diff_back (l : ℕ) (f : Weight) (i : ℤ) :
    diff l (back f) i = -diff (l+1) f (i-1) := by
  induction l generalizing i with
  | zero =>
    rw [diff_zero,diff_succ,diff_zero,sub_add_cancel,back]
    ring
  | succ l ih =>
    rw [diff_succ,ih,ih,diff_succ (l+1),sub_add_cancel,add_sub_cancel_right]
    ring

theorem Smooth.backward (h : Smooth R D (q+1) c f) (hd : 0 ≤ D) :
    Smooth R D q (c*D) (back f) := by
  refine ⟨mul_nonneg h.positive hd,?_⟩
  intro l hl i hi
  rw [diff_back,abs_neg,mul_assoc,←pow_succ']
  apply h.differences _ (by omega)
  push_cast
  apply (abs_sub _ _).trans
  rw [abs_one]
  linarith only [hi]

def rate (R : ℝ) (m : ℕ) := 8*(m+1:ℝ)^2/R

theorem rate_nonneg (hR : 0 < R) (m : ℕ) : 0 ≤ rate R m := by
  unfold rate
  positivity

theorem smooth_cutoff (hR : 0 < R) (hm : m ≤ k) :
    Smooth R (rate R m) m 1 (cutoff R k) := by
  refine ⟨zero_le_one,?_⟩
  intro l hl i _
  apply (cutoff_diff hR (hl.trans hm) i).trans
  rw [one_mul,rate]
  have hp : (l:ℝ) ≤ m := by exact_mod_cast hl
  gcongr

theorem smooth_defect (hR : 0 < R) (hm : (m:ℝ) ≤ R) (hs : 8*R ≤ s) :
    Smooth R (rate R m) m 4 (defect s R) := by
  refine ⟨by norm_num,?_⟩
  intro l hl i hi
  have hh := le_abs_self (i:ℝ)
  have hp : (l:ℝ) ≤ m := by exact_mod_cast hl
  rcases l with _|l
  · rw [diff_zero,pow_zero,mul_one]
    exact defect_bound (by linarith) hR (by linarith) (by linarith)
  apply (defect_diff hR (by linarith) (Nat.succ_pos l) (by linarith)).trans
  apply le_trans _ (le_mul_of_one_le_left (pow_nonneg (rate_nonneg hR _) _) (by norm_num))
  apply pow_le_pow_left₀ (by positivity)
  rw [rate]
  apply div_le_div_of_nonneg_right _ hR.le
  nlinarith only [hp,sq_nonneg ((m:ℝ)+1),sq_nonneg (m:ℝ),(Nat.cast_nonneg m : (0:ℝ) ≤ m)]

end Squeezing.WaveQuantum
