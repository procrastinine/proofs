import Kpz.ThermalState.BlockComposition

/-!
# Concatenating normalized interval states

A finite interval state remembers its length. Testing it against tensor
products proves that concatenation is associative, including empty
intervals. This avoids choosing any preferred parenthesization for a
sequence of blocks.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

open Kpz.Rows Kpz.Experiment

theorem ext_word {P Q : Obs d n}
    (h : ∀ x : Word d, ntr (P * word x 0 n) = ntr (Q * word x 0 n)) : P = Q := by
  have he (A : Obs d n) : ntr (P * A) = ntr (Q * A) := by
    conv_lhs => rw [← decompose_words A]
    conv_rhs => rw [← decompose_words A]
    simp only [Finset.mul_sum, Matrix.mul_smul, ntr_sum, ntr_smul, h]
  by_contra hne
  have hp := re_ntr_conjTranspose_mul_self_pos (P-Q) (sub_ne_zero.mpr hne)
  rw [ntr_mul_comm, Matrix.sub_mul, ntr_sub, he, sub_self, Complex.zero_re] at hp
  exact lt_irrefl _ hp

omit [NeZero d] in
theorem skip_skip (x : Word d) (l m : ℕ) : skip (skip x l) m = skip x (l+m) := by
  funext j; simp only [skip, Nat.add_assoc]

omit [NeZero d] in
theorem word_zero_length (x : Word d) : word x 0 0 = 1 := word_one _ le_rfl

theorem freeState_nonnegative (η : Bond d) (β : ℝ) (m : ℕ) :
    0 ≤ freeState η β m := stack_nonnegative η β [] m

theorem freeState_normalized (η : Bond d) (β : ℝ) (m : ℕ) :
    ntr (freeState η β m) = 1 := stack_normalized η β [] m

/-- A normalized positive state and its number of sites. -/
structure Segment (d : ℕ) where
  len : ℕ
  mat : Obs d len
  nonneg : 0 ≤ mat
  normalized : ntr mat = 1

namespace Segment

omit [NeZero d] in
def eval (P : Segment d) (x : Word d) := ntr (P.mat * word x 0 P.len)

theorem ext {P Q : Segment d} (hl : P.len = Q.len)
    (he : ∀ x, P.eval x = Q.eval x) : P = Q := by
  cases P with
  | mk m P hp h1 =>
    cases Q with
    | mk n Q hq h2 =>
      change m = n at hl
      subst n
      have h : P = Q := ext_word he
      subst Q
      rfl

/-- Independent product, with the first factor on the left. -/
def join (P Q : Segment d) : Segment d where
  len := P.len + Q.len
  mat := tensor P.mat Q.mat
  nonneg := tensor_nonnegative P.nonneg Q.nonneg
  normalized := by rw [tensor_ntr, P.normalized, Q.normalized, mul_one]

theorem eval_join (P Q : Segment d) (x : Word d) :
    (P.join Q).eval x = P.eval x * Q.eval (skip x P.len) := by
  change ntr (tensor P.mat Q.mat * word x 0 (P.len+Q.len)) = _
  rw [tensor_word, Nat.sub_zero, Nat.zero_sub]; rfl

theorem join_assoc (P Q R : Segment d) : (P.join Q).join R = P.join (Q.join R) := by
  refine ext (Nat.add_assoc P.len Q.len R.len) fun x => ?_
  rw [eval_join, eval_join, eval_join, eval_join, skip_skip, mul_assoc]; rfl

/-- The maximally mixed state on an arbitrary interval. -/
def mixed (n : ℕ) : Segment d := ⟨n, 1, zero_le_one, ntr_one⟩

theorem join_mixed (n m : ℕ) :
    (mixed (d := d) n).join (mixed m) = mixed (n+m) := by
  have he : tensor (1 : Obs d n) (1 : Obs d m) = 1 := by
    rw [tensor, pad_identity (by omega), pad_identity le_rfl, Matrix.one_mul]
  refine ext rfl fun x => ?_
  change ntr (tensor (1 : Obs d n) (1 : Obs d m) * word x 0 (n+m)) = ntr ((1 : Obs d (n+m)) * word x 0 (n+m))
  rw [he]

theorem eval_mixed_zero (x : Word d) : (mixed 0).eval x = 1 := by
  change ntr ((1 : Obs d 0) * word x 0 0) = 1
  rw [Matrix.one_mul, word_zero_length, ntr_one]

@[simp] theorem empty_join (P : Segment d) : (mixed 0).join P = P := by
  refine ext (Nat.zero_add P.len) fun x => ?_
  rw [eval_join, eval_mixed_zero, one_mul]
  exact congrArg P.eval (skip_zero _)

@[simp] theorem join_empty (P : Segment d) : P.join (mixed 0) = P := by
  refine ext rfl fun x => ?_
  rw [eval_join, eval_mixed_zero, mul_one]

/-- Test the state as a matrix of a specified length. The zero on
incorrect lengths is never needed for matching compositions. -/
def atLength (P : Segment d) (n : ℕ) : Obs d n :=
  if h : P.len = n then h ▸ P.mat else 0

omit [NeZero d] in
theorem length_eval (P : Segment d) (h : P.len = n) (x : Word d) :
    ntr (P.atLength n * word x 0 n) = P.eval x := by
  subst n; simp [atLength, eval]

omit [NeZero d] in
theorem length_apply (F : ∀ n, Obs d n →ₗ[ℝ] ℝ) (P : Segment d) (h : P.len = n) :
    F n (P.atLength n) = F P.len P.mat := by
  subst n; simp [atLength]

end Segment
end Kpz.ThermalState.Block
