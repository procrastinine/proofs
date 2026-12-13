module

public import Mbl.Heisenberg.Selection.Choice

/-!
# Local failures of the chosen pair of cores

A fault at a cell protects that core and its right neighbor. We take
the union over every candidate pair and every value of the controlling
spins before selecting the cuts. This avoids conditioning on the index
chosen by the field tests.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Windows

open Finset Matrix Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory

variable {b : Grid} {w : Windows b} {u : ℝ} {r : ℕ} {mesh : Mesh u r}

def outsideCube (J : Finset ℤ) : Set Sample := {ω | ∃ z ∈ J, 1 < |ω z|}

lemma outsideCube_local (J : Finset ℤ) :
    MeasurableSet[localSpace field J] (outsideCube J) := by
  let _ : MeasurableSpace Sample := localSpace field J
  simp only [outsideCube,Set.ofPred_exists,Set.ofPred_and]
  refine MeasurableSet.iUnion fun z => ?_
  by_cases hz : z ∈ J
  · have he : Measurable (fun ω : Sample => ω z) := by
      intro A hA
      exact site_le_local (σ := field) (s := (J : Set ℤ)) (i := z) hz _ ⟨A,hA,rfl⟩
    simp only [hz,Set.ofPred_true,Set.univ_inter]
    exact measurableSet_lt measurable_const (continuous_abs.measurable.comp he)
  · simp [hz]

namespace System

variable (D : w.System u mesh)

def coreFailure (l : ℤ) : Set Sample :=
  if hl : l ∈ b.cells then ⋃ i, ⋃ j, ⋃ z, (D.sol l hl i j z).fault else ∅

def fault (k : ℤ) : Set Sample :=
  outsideCube (b.around k R) ∪
  ((w.misses u (k-1) ∪ (w.misses u k ∪ w.misses u (k+1))) ∪
    (D.coreFailure k ∪ D.coreFailure (k+1)))

lemma coreFailure_local {l k : ℤ} (h : k ≤ l) (h' : l ≤ k+1) :
    MeasurableSet[localSpace field (b.around k R)] (D.coreFailure l) := by
  let _ : MeasurableSpace Sample := localSpace field (b.around k R)
  unfold coreFailure
  split
  · rename_i hl
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
      MeasurableSet.iUnion fun z =>
        localSpace_mono (fields_near hl h h' i j) _ (D.sol l hl i j z).fault_meas
  · exact MeasurableSet.empty

lemma fault_local (k : ℤ) (_hk : k ∈ b.cells) :
    MeasurableSet[localSpace field (b.around k R)] (D.fault k) := by
  let _ : MeasurableSpace Sample := localSpace field (b.around k R)
  have m (l : ℤ) (h : k-1 ≤ l) (h' : l ≤ k+1) : MeasurableSet (w.misses u l) :=
    localSpace_mono (cell_around h h') _ (w.misses_local u l)
  exact (outsideCube_local _).union
    (((m _ le_rfl (by omega)).union
      ((m k (by omega) (by omega)).union (m _ (by omega) le_rfl))).union
      ((D.coreFailure_local le_rfl (by omega)).union (D.coreFailure_local (by omega) le_rfl)))

lemma good_at {ω : Sample} {l k : ℤ} (h : k ≤ l) (h' : l ≤ k+1)
    (hB : ω ∉ outsideCube (b.around k R)) (ha : ω ∉ w.misses u (l-1))
    (hb : ω ∉ w.misses u l) (hf : ω ∉ D.coreFailure l) :
    D.good (D.choice ω) l ω := by
  intro hl
  refine ⟨⟨?_,?_,fun _ => D.choice_clean hl hb⟩,?_⟩
  · intro z hz
    exact le_of_not_gt fun he =>
      hB ⟨z,fields_near hl h h' _ _ hz,he⟩
  · intro hleft
    have he := b.mem_cells.mp hl
    exact D.choice_clean (b.mem_cells.mpr (by omega)) ha
  · intro z hz
    apply hf
    rw [coreFailure,dite_eq_left hl]
    exact Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨z,hz⟩⟩⟩

lemma good_of_not_fault {ω : Sample} {k : ℤ} (h : ω ∉ D.fault k) :
    D.good (D.choice ω) k ω ∧ D.good (D.choice ω) (k+1) ω := by
  simp only [fault,Set.mem_union,not_or] at h
  obtain ⟨hB,⟨ha,hb,hc⟩,hd,he⟩ := h
  exact ⟨D.good_at le_rfl (by omega) hB ha hb hd,
    D.good_at (by omega) le_rfl hB (by simpa only [add_sub_cancel_right] using hb) hc he⟩

end System

end Mbl.Heisenberg.Rotation.Windows
