module

public import Kpz.Profile.WaveSchurTails

/-!
# First and second primitives of the finite cumulative distribution
-/

@[expose] public section

noncomputable section

open Real Filter Set Finset
open scoped Topology

namespace Kpz.Profile.Schur

open Axis

namespace Mesh

variable (A : Mesh)


/-- Location of the mean in the scaled coordinates. -/
def center (t : ℝ) := A.h*(perimeter A.L t - 2*A.L)

/-- Half the variance, in the same coordinates. -/
def area (t : ℝ) := A.h^2*spread A.L t/2

def first (t : ℝ) (n : ℕ) :=
  A.h * G (coeff A.L) A.L (scale coeff A.L) t n

def second (t : ℝ) (n : ℕ) :=
  A.h^2 * (speed (coeff A.L) A.L (scale coeff A.L) t n -
    H (coeff A.L) A.L (scale coeff A.L) t n) / 2

lemma first_start (t : ℝ) : A.first t 0 = 0 := by
  simp [first,G,initial_Y,mul_comm]

lemma second_start (t : ℝ) : A.second t 0 = 0 := by
  simp [second,speed,H,initial_Y,energy,sq]

lemma first_step (t : ℝ) (n : ℕ) :
    A.first t (n+1) = A.first t n + A.h*A.cdf t n := by
  unfold first cdf coeff
  rw [G_succ Picard.flow A.length_pos.le,mul_add]

lemma second_step (t : ℝ) (n : ℕ) :
    A.second t (n+1) = A.second t n + A.h*((A.first t n+A.first t (n+1))/2) := by
  rw [first_step]
  unfold first second cdf speed coeff
  rw [H_succ Picard.flow A.length_pos.le,sum_range_succ _ (n+1)]
  ring

lemma first_pos (t : ℝ) (n : ℕ) : 0 ≤ A.first t n := by
  induction n with
  | zero => rw [first_start]
  | succ n ih => rw [first_step]; exact add_nonneg ih (mul_nonneg A.pos.le (A.cdf_nonneg _ _))

lemma second_pos (t : ℝ) (n : ℕ) : 0 ≤ A.second t n := by
  induction n with
  | zero => rw [second_start]
  | succ n ih =>
    rw [second_step]
    exact add_nonneg ih (mul_nonneg A.pos.le
      (div_nonneg (add_nonneg (A.first_pos _ _) (A.first_pos _ _)) (by norm_num)))

lemma first_left (t : ℝ) (n : ℕ) : A.first t n ≤ exp 9 * exp (A.s n) := by
  refine A.from_left (exp_pos _).le (A.first_start t) (fun j => ?_) n
  rw [first_step,add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left (A.left_tail t j) A.pos.le

lemma second_left (t : ℝ) (n : ℕ) : A.second t n ≤ 2*exp 9 * exp (A.s n) := by
  refine A.from_left (by positivity) (A.second_start t) (fun j => ?_) n
  rw [second_step,add_sub_cancel_left]
  apply mul_le_mul_of_nonneg_left _ A.pos.le
  have he : exp A.h ≤ 2 := by linarith only [A.exp_h,A.small]
  have hh := A.first_left t (j+1)
  rw [step,exp_add,← mul_assoc] at hh
  linarith only [hh,A.first_left t j,
    mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ exp 9 * exp (A.s j)), mul_pos (exp_pos 9) (exp_pos (A.s j))]

lemma truncated {a : ℕ → ℕ → ℝ} {b c : ℕ → ℝ} (hb : Summable b)
    (ha : ∀ n, HasSum (a n) (c n)) (h : ∀ n j, n < j → 0 ≤ a n j ∧ a n j ≤ b j) :
    Tendsto (fun n => c n - ∑ j ∈ range (n+1), a n j) atTop (𝓝 0) := by
  have he (n : ℕ) : c n - ∑ j ∈ range (n+1), a n j =
      ∑' j, a n (j+(n+1)) := by
    rw [← (ha n).tsum_eq,← (ha n).summable.sum_add_tsum_nat_add (n+1)]
    abel
  simp only [he]
  refine squeeze_zero (fun n => tsum_nonneg (fun j => (h n (j+(n+1)) (by omega)).1))
    (fun n => Summable.tsum_le_tsum (fun j => (h n (j+(n+1)) (by omega)).2)
      ((summable_nat_add_iff _).mpr (ha n).summable) ((summable_nat_add_iff _).mpr hb))
    ((tendsto_sum_nat_add b).comp (tendsto_add_atTop_nat 1))

end Mesh

end Kpz.Profile.Schur

