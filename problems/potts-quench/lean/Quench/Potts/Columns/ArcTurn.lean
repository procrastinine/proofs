module

public import Quench.Potts.Columns.ArcRows

/-!
# Rotation of an arbitrary field in separated space and time variables
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Spatial.Arcs

open Heat Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] {n m p l k : ℕ} {a b c β : ℝ}
local notation "X" => (Fin n → C)

variable [NeZero m]

/-- The value of an arbitrary diagonal probe at time zero, multiplied by the
field weight along a single spatial column. -/
def mark (s : Fin m → ℝ) (u g : C → ℝ) (x : Fin m → C) :=
  (∏ i, Real.exp (s i * g (x i))) * u (x 0)

theorem probe_paths (u : Fin n → C → ℝ) (M : Fin m → Matrix X X ℝ) :
    trace (probe u * ringProduct M) =
      ∑ x : Fin m → X, (∏ i, M i (x i) (x (finRotate m i))) * (∏ j, u j (x 0 j)) := by
  have h : probe u = Twist.closure (1 : Equiv.Perm X) (fun a => ∏ j, u j (a j)) := by
    ext x y
    by_cases he : x = y <;> simp [probe,Twist.closure,he,Ne.symm]
  rw [h,Twist.closure_path,Twist.ring_one]
  rfl

omit [NeZero m] in
theorem turn_bare {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i) (x : Fin m → X) :
    (∏ i, rectangle (finRotate n) (d i) (x i) (x (finRotate m i))) =
      ∏ j, column d (fun i => x i j) (fun i => x i (finRotate n j)) := by
  rw [column_cycle hd (fun j i => x i j)]
  dsimp only [rectangle,columnWeight]
  rw [Finset.prod_comm]
  simp only [prod_mul_distrib]

theorem turn [NeZero n] {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i)
    (s : Fin m → ℝ) (u g : Fin n → C → ℝ) :
    trace (probe u * ringProduct (fun i => step (d i) (s i) g 1)) =
      trace (fieldWord (column d) (fun j => mark s (u j) (g j))) := by
  rw [probe_paths,fieldWord,ringProduct_trace (NeZero.pos _)]
  refine Fintype.sum_equiv (Twist.transposeArray (Fin m) (Fin n) C) _ _ fun x => ?_
  simp only [step,Matrix.diagonal_mul,one_mul,source,mul_sum,Real.exp_sum,
    prod_mul_distrib,mark,Twist.transposeArray,Equiv.coe_fn_mk]
  rw [turn_bare hd,Finset.prod_comm]
  ring

omit [Fintype C] [DecidableEq C] in
theorem mark_one (s : Fin m → ℝ) :
    mark (C := C) s (fun _ => 1) (fun _ => 0) = fun _ => 1 := by
  funext x
  simp [mark]

omit [NeZero m] in
theorem word_bare {A : Matrix X X ℝ} (p : ℕ) :
    fieldWord A (fun _ : Fin p => fun _ => 1) = A^p := by
  simp [fieldWord,ringProduct_const]

omit [NeZero m] in
theorem peak [Nonempty C] {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i) :
    Nonempty (Peak (column (C := C) d)) := by
  obtain ⟨D⟩ := column_minorization (C := C) hd one_pos
  rw [one_smul] at D
  exact D.peak (column_gram hd)

end Quench.Potts.Spatial.Arcs
end
