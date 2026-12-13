module

public import Quench.Potts.Mesh
public import Quench.Matrices.GramTrace

/-!
# The spatial transfer of a periodic Potts mesh

Exchange the two periods by transposing a spin array. Each horizontal
interaction has an explicit Gram factor, so the resulting column
transfer has one as well. The mesh spacings may vary around the
imaginary-time circle.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts

open Matrix Real
variable {C : Type*} [Fintype C] [DecidableEq C] {n N : ℕ}

theorem ringProduct_const {A : Type*} [Monoid A] (n : ℕ) (a : A) :
    ringProduct (fun _ : Fin n => a) = a ^ n := by
  induction n with
  | zero => simp [ringProduct]
  | succ n ih => rw [ringProduct_succ, ih, pow_succ']

theorem trace_power_paths (hn : 0 < n) (M : Matrix C C ℝ) :
    trace (M ^ n) = ∑ a : Fin n → C, ∏ i, M (a i) (a (finRotate n i)) := by
  rw [← ringProduct_const]
  exact ringProduct_trace hn _

def columnWeight (d : Fin n → ℝ) (a : Fin n → C) :=
  ∏ i, (δ (a (finRotate n i)) (a i) + d i)

def column (d : Fin n → ℝ) : Matrix (Fin n → C) (Fin n → C) ℝ :=
  fun a b => (√(columnWeight d a) * √(columnWeight d b)) *
    ∏ i, (1 + q C * d i * δ (b (finRotate n i)) (a (finRotate n i)))

omit [Fintype C] in
theorem columnWeight_nonneg {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) (a : Fin n → C) :
    0 ≤ columnWeight d a := prod_nonneg fun i _ => add_nonneg (δ_nonneg _ _) (hd i)

private def feature (d : ℝ) (a : C) : Option C → ℝ
  | none => 1
  | some b => √(q C * d) * δ b a

private theorem feature_dot (a b : C) {d : ℝ} (hd : 0 ≤ d) :
    (∑ c, feature d a c * feature d b c) = 1 + q C * d * δ b a := by
  have hp := mul_nonneg (show 0 ≤ q C from Nat.cast_nonneg _) hd
  rw [Fintype.sum_option]
  simp only [feature, mul_one]
  refine congrArg (1 + ·) ?_
  rw [sum_eq_single b]
  · rw [δ_self, mul_one, mul_right_comm, mul_self_sqrt hp]
  · intro c _ hc
    simp [δ, hc]
  · simp

private def columnFactor (d : Fin n → ℝ) : Matrix (Fin n → C) (Fin n → Option C) ℝ :=
  fun a c => √(columnWeight d a) * ∏ i, feature (d i) (a (finRotate n i)) (c i)

theorem column_gram {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    Heat.Gram (column (C := C) d) := by
  refine ⟨Fin n → Option C, inferInstance, columnFactor d, ?_⟩
  ext a b
  change (√(columnWeight d a) * √(columnWeight d b)) *
    (∏ i, (1 + q C * d i * δ (b (finRotate n i)) (a (finRotate n i)))) = _
  have he := Fintype.prod_sum (fun i : Fin n => fun c : Option C =>
    feature (d i) (a (finRotate n i)) c * feature (d i) (b (finRotate n i)) c)
  simp only [feature_dot _ _ (hd _)] at he
  rw [he, mul_sum, Matrix.mul_apply]
  refine sum_congr rfl fun c _ => ?_
  rw [transpose_apply, prod_mul_distrib]
  dsimp only [columnFactor]
  ring

theorem column_cycle {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) (x : Fin N → Fin n → C) :
    (∏ j, column d (x j) (x (finRotate N j))) =
      (∏ j, columnWeight d (x j)) *
        ∏ j, ∏ i, (1 + q C * d i * δ (x (finRotate N j) (finRotate n i))
          (x j (finRotate n i))) := by
  unfold column
  rw [prod_mul_distrib, prod_mul_distrib,
    Equiv.prod_comp (finRotate N) (fun j => √(columnWeight d (x j))), ← prod_mul_distrib]
  refine congrArg (· * _) (prod_congr rfl fun j _ => ?_)
  exact mul_self_sqrt (columnWeight_nonneg hd _)

theorem rectangle_turn (hN : 0 < N) (hn : 0 < n) {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    trace (ringProduct (fun i => rectangle (C := C) (finRotate N) (d i))) =
      trace (column (C := C) d ^ N) := by
  rw [ringProduct_trace hn, trace_power_paths hN]
  let swap : (Fin n → Fin N → C) ≃ (Fin N → Fin n → C) :=
    ⟨fun x j i => x i j, fun y i j => y j i, fun _ => rfl, fun _ => rfl⟩
  refine Fintype.sum_equiv swap _ _ fun x => ?_
  rw [column_cycle hd]
  dsimp only [rectangle, columnWeight, swap]
  rw [prod_comm]
  simp only [prod_mul_distrib]
  rfl

theorem rectangle_multiple {m : ℕ} (hN : 0 < N) (hm : 0 < m) (hn : 0 < n)
    {d : ℝ} (hd : 0 ≤ d) :
    trace (rectangle (C := C) (finRotate (m*N)) d ^ n) ≤
      trace (rectangle (C := C) (finRotate N) d ^ n) ^ m := by
  rw [← ringProduct_const n, ← ringProduct_const n,
    rectangle_turn (Nat.mul_pos hm hN) hn (fun _ => hd),
    rectangle_turn hN hn (fun _ => hd)]
  exact (column_gram (fun _ => hd)).trace_multiple hm N

end Quench.Potts
