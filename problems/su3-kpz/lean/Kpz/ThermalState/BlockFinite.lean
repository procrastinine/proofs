import Kpz.ThermalState.BlockSegment

/-!
# The Gibbs matrix of a finite interval as a convex combination

Conditioning an independent sequence of blocks to end at the right
boundary gives the normalized Gibbs density exactly. This identity
applies in particular to any real linear functional on the matrix.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

variable (η : Bond d) (β : ℝ) (S : Scale (Z η β))

/-- A single block with length code j has j+1 sites. -/
def interval (j : ℕ) : Segment d :=
  ⟨j+1, state η β j, state_positive _ _ _, state_normalized _ _ _⟩

@[simp] theorem interval_zero : interval η β 0 = Segment.mixed 1 := by
  unfold interval Segment.mixed
  simp only [state_singleton]

/-- Independent product with no free margin. -/
def chain : List ℕ → Segment d
  | [] => Segment.mixed 0
  | j::js => (interval η β j).join (chain js)

theorem chain_length (js : List ℕ) : (chain η β js).len = span js 0 := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    change j+1 + (chain η β js).len = j+1 + span js 0
    rw [ih]

theorem chain_length_of_mem {js : List ℕ} (h : js ∈ pieces n) :
    (chain η β js).len = n := (chain_length _ _ _).trans ((mem_pieces _ _).mp h)

theorem chain_eval (x : Word d) (j : ℕ) (js : List ℕ) :
    (chain η β (j::js)).eval x =
      average η β x 0 j * (chain η β js).eval (skip x (j+1)) :=
  Segment.eval_join (interval η β j) (chain η β js) x

theorem total_pieces (x : Word d) (n : ℕ) :
    total η β S x 0 n = ∑ js ∈ pieces n, ((law η β S).product js:ℂ) * (chain η β js).eval x := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    cases n with
    | zero => simp [total_zero, pieces, chain, Segment.eval_mixed_zero]
    | succ n =>
      rw [total_step, sum_pieces]
      refine sum_congr rfl fun j _ => ?_
      rw [Nat.sub_zero, Nat.zero_sub, ih _ (by omega), Finset.mul_sum]
      refine sum_congr rfl fun js _ => ?_
      rw [Law.product_cons, Complex.ofReal_mul, chain_eval, part]
      ring

theorem free_pieces_word (x : Word d) (n : ℕ) :
    ntr (freeState η β n * word x 0 n) =
      ∑ js ∈ pieces n, ((law η β S).conditioned n js:ℂ) * (chain η β js).eval x := by
  rw [freeState_eval]
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ((law η β S).upos n).ne')
  rw [← total, total_pieces, Finset.mul_sum]
  refine sum_congr rfl fun js _ => ?_
  rw [Law.conditioned, Complex.ofReal_div, ← mul_assoc,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr ((law η β S).upos n).ne')]

theorem free_pieces (n : ℕ) :
    freeState η β n =
      ∑ js ∈ pieces n, (law η β S).conditioned n js • (chain η β js).atLength n := by
  apply ext_word
  intro x
  rw [free_pieces_word η β S x n, Finset.sum_mul, ntr_sum]
  refine sum_congr rfl fun js hjs => ?_
  rw [← Complex.coe_smul, Matrix.smul_mul, ntr_smul,
    Segment.length_eval _ (chain_length_of_mem _ _ hjs)]

theorem free_pieces_apply (F : ∀ n : ℕ, Obs d n →ₗ[ℝ] ℝ) (n : ℕ) :
    F n (freeState η β n) =
      ∑ js ∈ pieces n, (law η β S).conditioned n js *
        F (chain η β js).len (chain η β js).mat := by
  rw [free_pieces η β S, map_sum]
  refine sum_congr rfl fun js hjs => ?_
  rw [map_smul, smul_eq_mul, Segment.length_apply F _ (chain_length_of_mem _ _ hjs)]

end Kpz.ThermalState.Block
