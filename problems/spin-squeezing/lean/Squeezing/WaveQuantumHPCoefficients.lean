module

public import Squeezing.WaveQuantumHPShift

@[expose] public section

/-!
# Holstein–Primakoff coefficients beyond the last spin level
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

namespace Spin
open scoped InnerProductSpace ENNReal
open Complex (I)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} {e : HilbertBasis (Config ι) ℂ E}
variable {A B : Observable ι ℂ} {X Y : E →L[ℂ] E} {K : ℝ}

namespace HP
variable {i j : ι} {α β : ℕ → ℕ} {f g : ℕ → ℝ} {M : ℕ}

/-- Twice the spin is the natural number `M`. Above level `M` every
matrix element of the spin vanishes. -/
def level (M n : ℕ) : ℝ := if n ≤ M then (M:ℝ)-2*n else 0
def amplitude (M n : ℕ) := Real.sqrt (((M-n:ℕ):ℝ)*(n+1))
def reverse (M n : ℕ) : ℝ := if n=0 then 0 else amplitude M (n-1)

theorem level_abs (M n : ℕ) : |level M n| ≤ M := by
  unfold level
  split
  next h =>
    have hl : (n:ℝ) ≤ M := by exact_mod_cast h
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) n]
  simp

theorem level_zero (M : ℕ) : level M 0 = M := by simp [level]

theorem level_strict (h : 0 < M) {n : ℕ} (hn : 0 < n) : level M n < M := by
  unfold level
  split
  · exact sub_lt_self _ (by positivity)
  positivity

theorem amplitude_abs (M n : ℕ) : |amplitude M n| ≤ M := by
  rw [amplitude,abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_iff]
  refine ⟨Nat.cast_nonneg _,?_⟩
  by_cases hn : n < M
  · rw [sq]
    exact mul_le_mul (by exact_mod_cast (Nat.sub_le M n)) (by exact_mod_cast hn)
      (by positivity) (by positivity)
  rw [Nat.sub_eq_zero_of_le (le_of_not_gt hn),Nat.cast_zero,zero_mul]
  positivity

theorem reverse_zero (M : ℕ) : reverse M 0 = 0 := by simp [reverse]

theorem reverse_succ (M n : ℕ) : reverse M (n+1) = amplitude M n := by
  simp [reverse]

theorem reverse_abs (M n : ℕ) : |reverse M n| ≤ M := by
  cases n
  · simp [reverse_zero]
  rw [reverse_succ]
  exact amplitude_abs _ _

theorem amplitude_outside {n : ℕ} (hn : M ≤ n) : amplitude M n = 0 := by
  simp [amplitude,Nat.sub_eq_zero_of_le hn]

theorem reverse_outside {n : ℕ} (hn : M < n) : reverse M n = 0 := by
  cases n
  · exact reverse_zero _
  rw [reverse_succ]
  exact amplitude_outside (by omega)

theorem amplitude_sq (M n : ℕ) : amplitude M n^2 = ((M-n:ℕ):ℝ)*(n+1) :=
  Real.sq_sqrt (by positivity)

theorem reverse_sq (M n : ℕ) : reverse M n^2 = ((M+1-n:ℕ):ℝ)*n := by
  cases n
  · simp [reverse_zero]
  next n =>
    rw [reverse_succ,amplitude_sq,Nat.succ_sub_succ_eq_sub,Nat.cast_succ]

theorem amplitude_difference (M n : ℕ) : amplitude M n^2 - reverse M n^2 = level M n := by
  by_cases h : n ≤ M
  · rw [amplitude_sq,reverse_sq,Nat.cast_sub h,Nat.cast_sub (by omega : n ≤ M+1),
      Nat.cast_add,Nat.cast_one,level,ite_eq_left h]
    ring
  rw [amplitude_outside (by omega : M ≤ n),reverse_outside (by omega : M < n),level,ite_eq_right h]
  norm_num

theorem level_step (M n : ℕ) :
    (level M n-level M (n+1))*amplitude M n = 2*amplitude M n := by
  by_cases h : n < M
  · rw [level,level,ite_eq_left h.le,ite_eq_left (show n+1 ≤ M from h),Nat.cast_succ]
    ring
  rw [amplitude_outside (le_of_not_gt h),mul_zero,mul_zero]

theorem reverse_step (M n : ℕ) :
    (level M n-level M (n-1))*reverse M n = -2*reverse M n := by
  cases n
  · simp [reverse_zero]
  next n =>
    rw [reverse_succ,Nat.add_sub_cancel,←neg_sub,neg_mul,level_step,neg_mul]

end HP
end Spin
end Squeezing.WaveQuantum
