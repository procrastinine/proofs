module

public import Quench.Potts.Columns.ArcMesh

/-!
# Moving all nontrivial marks to a single arc around the detector
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Spatial.Arcs

open Heat Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] {n m p l k : ℕ} {a b c β : ℝ}
local notation "X" => (Fin n → C)

/-- Leave an interval of length ℓ free of fields between a right and left
neighbourhood of the detector. -/
def pad {A : Type*} (z : A) (u : Fin p → A) (v : Fin k → A) (l : ℕ) : Fin (p + (l+k)) → A :=
  Fin.append u (Fin.append (fun _ : Fin l => z) v)

theorem shift_word {A : Type*} [Fintype A] [DecidableEq A]
    (M : Matrix A A ℝ) (u : Fin p → A → ℝ) (v : Fin k → A → ℝ) (l : ℕ) :
    trace (fieldWord M (pad (fun _ => 1) u v l)) =
      trace (fieldWord M (Fin.append v u) * M^l) := by
  simp only [fieldWord,pad,ringProduct_add,Fin.append_left,Fin.append_right,
    Matrix.diagonal_one,one_mul,ringProduct_const]
  rw [← Matrix.mul_assoc,Matrix.trace_mul_comm,Matrix.mul_assoc]

omit [DecidableEq C] in
theorem reading_bound (g u : Fin n → C → ℝ) (s : ℝ) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ m : ℕ, ∀ [NeZero m], ∀ j x, |readings m s u g j x| ≤ F := by
  let F := ∑ j, ∑ i, (|u j i| + |g j i|)
  have hf : 0 ≤ F := sum_nonneg fun j _ => sum_nonneg fun i _ => by positivity
  have he (j : Fin n) (i : C) : |u j i| + |g j i| ≤ F := by
    refine le_trans (single_le_sum (f := fun i => |u j i|+|g j i|)
      (fun i _ => by positivity) (mem_univ i)) ?_
    exact single_le_sum (f := fun j => ∑ i, (|u j i|+|g j i|))
      (fun j _ => sum_nonneg fun i _ => by positivity) (mem_univ j)
  refine ⟨Real.exp (|s| * F)*F,by positivity,fun m _ j x => ?_⟩
  rw [readings,mark,← Real.exp_sum,abs_mul,abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) ((le_add_of_nonneg_right
    (abs_nonneg _)).trans (he j _)) (abs_nonneg _) (Real.exp_pos _).le
  rw [← weights_sum m s,Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (abs_nonneg _)).trans
    (he j _)) (abs_nonneg _)

variable [NeZero m]

omit [Fintype C] [DecidableEq C] in
theorem reading_append (u g : Fin p → C → ℝ) (v h : Fin k → C → ℝ) (s : ℝ) :
    readings m s (Fin.append u v) (Fin.append g h) =
    Fin.append (readings m s u g) (readings m s v h) := by
  funext j
  induction j using Fin.addCases <;> simp only [readings,Fin.append_left,Fin.append_right]

theorem reading_shift (u g : Fin p → C → ℝ) (v h : Fin k → C → ℝ) (s : ℝ) (l : ℕ) :
    trace (fieldWord (bridge m a b c)
      (readings m s (pad (fun _ => 1) u v l) (pad (fun _ => 0) g h l))) =
    trace (fieldWord (bridge m a b c)
      (readings m s (Fin.append v u) (Fin.append h g)) * bridge m a b c ^ l) := by
  have he : readings (C := C) (n := l) m s (fun _ _ => 1) (fun _ _ => 0) =
      fun _ _ => 1 := by
    funext j
    exact mark_one _
  rw [pad,pad,reading_append,reading_append,he,reading_append]
  exact shift_word _ _ _ _

end Quench.Potts.Spatial.Arcs
end
