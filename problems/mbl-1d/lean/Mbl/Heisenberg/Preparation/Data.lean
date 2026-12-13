module

public import Mbl.Heisenberg.Selection.Fault
public import Mbl.Heisenberg.Assembly.Support
public import Mbl.Heisenberg.Assembly.Initial
public import Mbl.Heisenberg.Assembly.Error

/-!
# A measurable choice of the initial diagonal interaction
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Rotation

namespace Windows.System

variable {b : Grid} {w : Windows b} {u : ℝ} {r : ℕ} {mesh : Mesh u r}
    (D : w.System u mesh)

/-- The grid uses one discrete tag per cell, identifying the chosen
cut. Real fields at every site use the common mesh. -/
def data : Data b where
  E k ω := D.E (D.choice ω) k ω
  P k ω := D.P (D.choice ω) k ω
  fault := D.fault
  mesh _ := mesh.bin
  tag k ω := (D.choice ω k).val

lemma choices_eq {ω ω' : Sample} (he : D.data.same ω ω') : D.choice ω = D.choice ω' := by
  funext k
  by_cases hk : k ∈ b.cells
  · exact Fin.ext (he.2 k hk)
  rw [D.choice_outside k hk,D.choice_outside k hk]

lemma data_initial {ω : Sample} (hh : D.data.good 1 b.n ω) : D.data.Initial (u^4096) ω := by
  apply D.initial (D.choice ω) ω
  intro k hk
  exact (D.good_of_not_fault (hh k hk (b.mem_cells.mp hk).1 (b.mem_cells.mp hk).2)).1

lemma tag_local (k : ℤ) : Measurable[localSpace field (b.around k R)] (D.data.tag k) := by
  let _ : MeasurableSpace Sample := localSpace field (b.around k R)
  exact (measurable_of_countable (Fin.val : Fin w.t → ℕ)).comp
    ((D.choice_local k).mono (localSpace_mono (cell_around (by omega) (by omega))) le_rfl)

lemma mesh_count (i : ℤ) (x : ℝ) : (D.data.mesh i x:ℝ) < Real.exp D.K := by
  rw [D.exp_K]
  exact (mesh.count x).trans_le (pow_le_pow_right₀ (le_trans (by norm_num) D.hu) (by omega))

lemma tag_count (k : ℤ) (ω : Sample) : (D.data.tag k ω:ℝ) < Real.exp D.K := by
  rw [D.exp_K]
  have hlt : (D.data.tag k ω:ℝ) < w.t := Nat.cast_lt.mpr (D.choice ω k).isLt
  exact (hlt.trans_le (w.candidate_count D.hB)).trans_le
    (le_self_pow₀ (le_trans (by norm_num) D.hu) (by have := CoreProblem.degree_pos r; omega))

lemma good_at_cell {j k l : ℤ} {ω : Sample} (hg : D.data.good j k ω) (hl : j ≤ l)
    (hl' : l ≤ k) : D.good (D.choice ω) l ω := by
  intro hm
  exact (D.good_of_not_fault (hg l hm hl hl')).1 hm

end Windows.System

end Rotation

end Mbl.Heisenberg
