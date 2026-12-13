module

public import Mbl.Memory.Region

/-!
# Cancellation of the diagonal obstruction

For a recursion that inverts commutation with a diagonal matrix, the
diagonal is the only obstruction. A second recursion, built from
interpolation polynomials, tests the residual against a single spectral
projection by cyclicity of the trace. Only the spectrum on one reducing
sector must separate the selected configuration. The perturbation may
have arbitrary complex entries.

-/

@[expose] public section

noncomputable section

namespace Mbl.Memory

open Matrix
open scoped Matrix.Norms.L2Operator

open Ising

namespace ProductSystem

variable {ι : Type*} [Fintype ι]
    {D V : Matrix ι ι ℂ} {P B : ℕ → Matrix ι ι ℂ} {r : ℕ}

/-- The residual that the next correction must cancel. -/
def residual (V X : Matrix ι ι ℂ) : Matrix ι ι ℂ := X * V - V * X

/-- Identities up to order `r` in commutation with `D + s V`. -/
structure Recursion (D V : Matrix ι ι ℂ) (P : ℕ → Matrix ι ι ℂ) (r : ℕ) : Prop where
  start : D * P 0 - P 0 * D = 0
  step : ∀ n < r, D * P (n + 1) - P (n + 1) * D = residual V (P n)

/-- Identities at every order for a test polynomial. -/
structure Test (D V : Matrix ι ι ℂ) (B : ℕ → Matrix ι ι ℂ) : Prop where
  start : D * B 0 - B 0 * D = 0
  step : ∀ n, D * B (n + 1) - B (n + 1) * D = residual V (B n)

theorem trace_residual (V X Y : Matrix ι ι ℂ) :
    trace (residual V X * Y) = trace (X * (V * Y - Y * V)) := by
  rw [residual, sub_mul, mul_sub, trace_sub, trace_sub, Matrix.mul_assoc,
    ← Matrix.mul_assoc X Y, trace_mul_cycle X Y V]

/-- A trace test at order `n` can be transferred to order `n+1` by
reducing the residual order by one. The final trace vanishes. -/
theorem Recursion.trace_test (hp : Recursion D V P r) (hb : Test D V B) (n : ℕ) :
    trace (residual V (P r) * B n) = 0 := by
  have he (X : Matrix ι ι ℂ) (j : ℕ) :
      trace (residual V X * B j) = trace ((D * X - X * D) * B (j + 1)) := by
    rw [trace_residual, ← neg_sub (B j * V) (V * B j),
      show B j * V - V * B j = _ from (hb.step j).symm, mul_neg, trace_neg,
      ← trace_residual, residual, ← Matrix.trace_neg, ← neg_mul, neg_sub]
  induction r generalizing n with
  | zero => rw [he, hp.start, zero_mul, trace_zero]
  | succ k ih =>
    rw [he, hp.step k (Nat.lt_succ_self _)]
    exact ih ⟨hp.start, fun l hl => hp.step l (Nat.lt_succ_of_lt hl)⟩ _

/-- Coefficients after multiplication by `D + s V`. -/
def raiseOrder (D V : Matrix ι ι ℂ) (B : ℕ → Matrix ι ι ℂ) :
    ℕ → Matrix ι ι ℂ
  | 0 => D * B 0
  | n + 1 => D * B (n + 1) + V * B n

theorem Test.raise (h : Test D V B) : Test D V (raiseOrder D V B) where
  start := by
    rw [raiseOrder, Matrix.mul_assoc, ← mul_sub, h.start, mul_zero]
  step n := by
    have he (X Y : Matrix ι ι ℂ) :
        D * (D * X + V * Y) - (D * X + V * Y) * D =
          D * (D * X - X * D) + V * (D * Y - Y * D) + (D * V - V * D) * Y := by
      noncomm_ring
    rw [raiseOrder, he, h.step]
    cases n with
    | zero =>
      rw [h.start, raiseOrder]
      unfold residual
      noncomm_ring
    | succ n =>
      rw [h.step, raiseOrder]
      unfold residual
      noncomm_ring

/-- Subtracting a scalar times another test preserves the recursion. -/
theorem Test.sub_smul (h : Test D V B) (g : Test D V P) (z : ℂ) :
    Test D V (fun n => B n - z • P n) where
  start := by
    simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, sub_sub_sub_comm
      (D * B 0) _ (B 0 * D), ← smul_sub, h.start, g.start, smul_zero, sub_zero]
  step n := by
    simp only [residual, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [sub_sub_sub_comm (D * B _), ← smul_sub, h.step, g.step]
    simp only [residual, smul_sub]
    abel

variable [DecidableEq ι] {E : ι → ℝ} {w : ι → ℂ}

/-- A reducing diagonal mask times a polynomial in the classical
energies is the constant coefficient of a test. -/
theorem interpolation (hw : Commute (diagonal w) V) (E : ι → ℝ) (s : Finset ι) :
    ∃ B, Test (realDiag E) V B ∧
      B 0 = diagonal (fun i => w i * ∏ j ∈ s, ((E i : ℂ) - (E j : ℂ))) := by
  induction s using Finset.induction_on with
  | empty =>
    let B : ℕ → Matrix ι ι ℂ := fun n => if n = 0 then diagonal w else 0
    refine ⟨B, ⟨?_, ?_⟩, by simp [B]⟩
    · simp [B, realDiag, Matrix.diagonal_mul_diagonal, mul_comm]
    · intro n
      cases n <;> simp [B, residual, hw.eq]
  | @insert j s hj ih =>
    obtain ⟨B, hb, he⟩ := ih
    refine ⟨_, hb.raise.sub_smul hb (E j), ?_⟩
    rw [raiseOrder, he, realDiag, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul,
      Matrix.diagonal_sub]
    congr 1
    funext i
    rw [Pi.smul_apply, smul_eq_mul, Finset.prod_insert hj]
    ring

/-- The tested diagonal entry vanishes even if all other eigenvalues
are degenerate. The selected label must be simple only within the mask. -/
theorem Recursion.residual_diag (hp : Recursion (realDiag E) V P r) (x : ι)
    (hw : Commute (diagonal w) V) (hx : w x ≠ 0)
    (hg : ∀ y, w y ≠ 0 → x ≠ y → E x ≠ E y) : residual V (P r) x x = 0 := by
  classical
  let s := Finset.univ.filter fun i => w i ≠ 0 ∧ x ≠ i
  obtain ⟨B, hb, he⟩ := interpolation hw E s
  have ht := hp.trace_test hb 0
  rw [he, trace] at ht
  simp only [Matrix.diag_apply, Matrix.mul_diagonal] at ht
  rw [Finset.sum_eq_single x] at ht
  · refine (mul_eq_zero.mp ht).resolve_right (mul_ne_zero hx ?_)
    exact Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr (fun h => hg j (Finset.mem_filter.mp hj).2.1
        (Finset.mem_filter.mp hj).2.2 (Complex.ofReal_injective h))
  · intro i _ hi
    by_cases hn : w i = 0
    · simp [hn]
    · have him : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn, hi.symm⟩
      rw [Finset.prod_eq_zero him (sub_self _), mul_zero, mul_zero]
  · simp

end ProductSystem
end Mbl.Memory
