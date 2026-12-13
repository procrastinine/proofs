module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-!
# Falling factorials for the linearized flag Toda equation

The height vector associated with a polynomial `p` has entry
`x (d-x) p(x-1)`. In the falling factorial basis, taking its centred
second difference gives just two terms. Back substitution gives a
monic eigenpolynomial of each degree below `d-1`. Its value at the
first height is nonzero, so restriction to the integer heights
produces an actual eigenvector.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace Kpz.Profile.Toda

/-- The real Cartan matrix, with heights numbered from one. -/
def cartan (d : ℕ) : Matrix (Fin (d-1)) (Fin (d-1)) ℝ :=
  (CartanMatrix.A (d-1)).map (Int.cast : ℤ → ℝ)

/-- Index zero is the first mode, of eigenvalue two. -/
def eigen (n : ℕ) : ℝ := ((n:ℝ)+1)*(n+2)

lemma eigen_strict : StrictMono eigen := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold eigen
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) n]

lemma eigen_pos (n : ℕ) : 0 < eigen n := by unfold eigen; positivity

@[simp] lemma eigen_zero : eigen 0 = 2 := by norm_num [eigen]

def sample (d : ℝ) (p : ℝ[X]) (x : ℝ) := x * (d-x) * p.eval (x-1)

@[simp] lemma sample_zero (d : ℝ) (p : ℝ[X]) : sample d p 0 = 0 := by simp [sample]

@[simp] lemma sample_last (d : ℝ) (p : ℝ[X]) : sample d p d = 0 := by simp [sample]

def lower (d : ℝ) (n : ℕ) : ℝ := eigen n * ((n:ℝ)+2-d)

private lemma falling_left (n : ℕ) (x : ℝ) :
    (descPochhammer ℝ (n+1)).eval x = x * (descPochhammer ℝ n).eval (x-1) := by
  rw [descPochhammer_succ_left,eval_mul,eval_X,eval_comp,eval_sub,eval_X,eval_one]

/-- The two coefficients of the weighted second difference. -/
theorem falling_step (d x : ℝ) (n : ℕ) :
    2 * sample d (descPochhammer ℝ (n+1)) x -
      sample d (descPochhammer ℝ (n+1)) (x-1) -
      sample d (descPochhammer ℝ (n+1)) (x+1) =
    eigen (n+1) * (descPochhammer ℝ (n+1)).eval (x-1) +
      lower d n * (descPochhammer ℝ n).eval (x-1) := by
  unfold sample lower eigen
  rw [add_sub_cancel_right,falling_left n x,
    mul_comm (x-1) (d-(x-1)),mul_assoc (d-(x-1)),← falling_left (n+1) (x-1),
    descPochhammer_succ_eval (n+1),descPochhammer_succ_eval n]
  push_cast
  ring

/-- For fixed `μ` this solves the triangular equations from the
highest coefficient down. -/
def solve (d μ : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | n+1 => descPochhammer ℝ (n+1) + C (lower d n / (μ - eigen n)) * solve d μ n

theorem solve_degree (d μ : ℝ) (n : ℕ) : (solve d μ n).natDegree = n := by
  induction n with
  | zero => simp [solve]
  | succ n ih =>
    rw [solve,natDegree_add_eq_left_of_natDegree_lt,descPochhammer_natDegree]
    exact (natDegree_C_mul_le _ _).trans_lt (by rw [ih,descPochhammer_natDegree]; omega)

theorem solve_monic (d μ : ℝ) (n : ℕ) : (solve d μ n).Monic := by
  cases n with
  | zero => simp [solve]
  | succ n =>
    rw [solve,Monic.def,leadingCoeff_add_of_degree_lt']
    · exact (monic_descPochhammer ℝ _).leadingCoeff
    · exact degree_lt_degree ((natDegree_C_mul_le _ _).trans_lt
        (by rw [solve_degree,descPochhammer_natDegree]; omega))

private lemma solve_eval (d μ x : ℝ) (n : ℕ) :
    (solve d μ (n+1)).eval x =
      (descPochhammer ℝ (n+1)).eval x + lower d n / (μ - eigen n) * (solve d μ n).eval x := by
  rw [solve,eval_add,eval_mul,eval_C]

lemma solve_first {d μ : ℝ} {n : ℕ} (hd : (n:ℝ)+1 < d) (hm : eigen n ≤ μ) :
    (solve d μ n).eval 0 ≠ 0 := by
  induction n with
  | zero => simp [solve]
  | succ n ih =>
    have hn := (eigen_strict (Nat.lt_succ_self n)).trans_le hm
    push_cast at hd
    have hl : lower d n ≠ 0 :=
      mul_ne_zero (eigen_pos n).ne' (sub_ne_zero.mpr (by linarith only [hd]))
    rw [solve_eval,descPochhammer_ne_zero_eval_zero ℝ (Nat.succ_ne_zero n),zero_add]
    exact mul_ne_zero (div_ne_zero hl (sub_pos.mpr hn).ne') (ih (by linarith only [hd]) hn.le)

private lemma solve_step (d μ x : ℝ) (n : ℕ) (hm : eigen n ≤ μ) :
    2 * sample d (solve d μ n) x - sample d (solve d μ n) (x-1) -
      sample d (solve d μ n) (x+1) =
    μ * (solve d μ n).eval (x-1) + (eigen n - μ) * (descPochhammer ℝ n).eval (x-1) := by
  induction n with
  | zero => simp only [solve,sample,descPochhammer_zero,eval_one,eigen_zero]; ring
  | succ n ih =>
    have hn := (eigen_strict (Nat.lt_succ_self n)).trans_le hm
    have he := falling_step d x n
    have hg := ih hn.le
    unfold sample at he hg ⊢
    simp only [solve_eval]
    have hc : lower d n / (μ - eigen n) * (μ - eigen n) = lower d n :=
      div_mul_cancel₀ _ (sub_pos.mpr hn).ne'
    linear_combination he + lower d n / (μ - eigen n) * hg -
      (descPochhammer ℝ n).eval (x-1) * hc

def mode (d : ℝ) (n : ℕ) := solve d (eigen n) n

@[simp] lemma mode_zero (d : ℝ) : mode d 0 = 1 := rfl

lemma mode_first {d : ℝ} {n : ℕ} (hd : (n:ℝ)+1 < d) : (mode d n).eval 0 ≠ 0 :=
  solve_first hd le_rfl

theorem mode_step (d x : ℝ) (n : ℕ) :
    2 * sample d (mode d n) x - sample d (mode d n) (x-1) -
      sample d (mode d n) (x+1) = eigen n * (mode d n).eval (x-1) := by
  simpa only [mode,sub_self,zero_mul,add_zero] using solve_step d (eigen n) x n le_rfl

end Kpz.Profile.Toda
