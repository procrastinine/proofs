import Kpz.YangianCorrected.CoefficientProduct
import Kpz.YangianCorrected.CoefficientTrace

/-!
# Explicit coefficients of the fundamental series

The first term in the recursion supplies the traceless part. The second
term imposes unit determinant. All entries are polynomials in the
generators, whether or not the generators satisfy the Yangian relations.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Fundamental

open Axis Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type*} [Ring A]

variable [Algebra ℂ A] {q j : Triple A} {M : ℕ → Block A} {n : ℕ}

def step (q j : Triple A) (M : ℕ → Block A) (n : ℕ) :=
  correction (error q j 0 (M n)) - (2:ℂ)⁻¹ • determinant M (n+1)

def partialSeries (q j : Triple A) : ℕ → ℕ → Block A
  | 0 => delta (Block A)
  | n+1 => Function.update (partialSeries q j n) (n+1) (step q j (partialSeries q j n) n)

def series (q j : Triple A) (n : ℕ) := partialSeries q j n n

theorem partial_agrees (q j : Triple A) {m n : ℕ} (hl : m ≤ n) :
    partialSeries q j n m = series q j m := by
  induction n,hl using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rwa [partialSeries,Function.update_of_ne (by omega : m ≠ n+1)]

theorem partial_zero (q j : Triple A) {m n : ℕ} (hl : n < m) :
    partialSeries q j n m = 0 := by
  induction n with
  | zero => cases m with
    | zero => omega
    | succ m => rfl
  | succ n ih =>
    rw [partialSeries,Function.update_of_ne (by omega : m ≠ n+1)]
    exact ih (by omega)

theorem partial_base (q j : Triple A) (n : ℕ) : partialSeries q j n 0 = 1 :=
  partial_agrees q j (Nat.zero_le n)

theorem series_zero (q j : Triple A) : series q j 0 = 1 := rfl

theorem series_next (q j : Triple A) (n : ℕ) :
    series q j (n+1) = step q j (partialSeries q j n) n := by
  rw [series,partialSeries,Function.update_self]

omit [Algebra ℂ A] in
theorem invariant_zero (q : Triple A) : Invariant q 0 := by intro i; rw [lie_zero]

omit [Algebra ℂ A] in
theorem invariant_one (q : Triple A) : Invariant q 1 := by
  intro i
  rw [Ring.lie_def,mul_one,one_mul,sub_self]

omit [Algebra ℂ A] in
theorem lag_invariant (hi : ∀ i, Invariant q (M i)) (k : ℕ) :
    Invariant q (lag M k) := by cases k with
  | zero => exact invariant_zero _
  | succ k => exact hi k

omit [Algebra ℂ A] in
theorem error_zero (q j : Triple A) : error q j 0 0 = 0 := by
  funext i
  simp [error,solved,applyPair]

omit [Algebra ℂ A] in
theorem error_one (q j : Triple A) : error q j 1 0 = 0 := by
  funext i
  simp [error,solved,applyPair]

theorem determinant_start (M : ℕ → Block A) (h : M 0 = 1) : determinant M 0 = 1 := by
  simp [determinant,convolution,dual,shift,h,sharp_one]

omit [Algebra ℂ A] in
theorem tr_sub (X Y : Block A) : tr (X-Y) = tr X - tr Y := by
  rw [eq_sub_iff_add_eq,← tr_add,sub_add_cancel]

theorem half_mul (X : A) : 2 * ((2:ℂ)⁻¹ • X) = X := by
  rw [two_mul,← two_smul ℂ,smul_inv_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem Invariant.sub_half {X Y : Block A} (hx : Invariant q X) (hy : Invariant q Y) :
    Invariant q (X - (2:ℂ)⁻¹ • Y) := by
  intro i
  rw [lie_sub,hx i,Ring.lie_def,mul_smul_comm,smul_mul_assoc,← smul_sub,← Ring.lie_def,
    hy i,smul_zero,sub_zero]

theorem error_sub_half {X Y W : Block A} (he : error q j X Y = 0)
    (hw : W = scalar (W 0 0)) : error q j (X - (2:ℂ)⁻¹ • W) Y = 0 := by
  funext i
  have ht : ⁅T (A:=A) i,W⁆ = 0 := by rw [hw]; exact separate (fun _ => W 0 0) i i
  rw [add_correction,lie_sub,Ring.lie_def (T (A:=A) i) ((2:ℂ)⁻¹ • W),mul_smul_comm,
    smul_mul_assoc,← smul_sub,← Ring.lie_def,ht,smul_zero,sub_zero,← add_correction,he]

theorem step_det (q j : Triple A) (n : ℕ) (hd : determinant M (n+1) =
    scalar (determinant M (n+1) 0 0)) :
    scalar (tr (step q j M n)) = -determinant M (n+1) := by
  have hh : tr ((2:ℂ)⁻¹ • determinant M (n+1)) = determinant M (n+1) 0 0 := by
    have hm (X : Block A) : tr ((2:ℂ)⁻¹ • X) = (2:ℂ)⁻¹ • tr X := by
      simp [tr,smul_add]
    rw [hm,hd,trace_scalar,two_mul,smul_add,← two_smul ℂ,smul_inv_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
    rfl
  rw [step,tr_sub,correction_trace,hh,eq_neg_iff_add_eq_zero]
  conv_lhs => rhs; rw [hd]
  rw [← scalar_add,sub_add_cancel,scalar_zero]

end Fundamental
end Kpz.Yangian.Corrected
