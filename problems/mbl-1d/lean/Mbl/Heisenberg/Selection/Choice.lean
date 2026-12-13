module

public import Mbl.Heisenberg.Assembly.Measurable

/-!
# A measurable choice of a clean cut

Each cell uses the first candidate with a field gap. The fallback
index is used when every candidate fails, and also at indices outside
the volume. The entire decision in a cell reads only its own fields.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Windows

open Finset Matrix Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory

variable {b : Grid} {w : Windows b} {u : ℝ} {r : ℕ} {mesh : Mesh u r}

variable (w) (u)

def rejected (k : ℤ) (j : Fin w.t) : Set Sample :=
  {ω | ¬ Clean (w.cut k j).sites 1 (2*(u^64)⁻¹) ω}

def misses (k : ℤ) : Set Sample :=
  if k ∈ b.cells then ⋂ j, w.rejected u k j else ∅

lemma rejected_local (k : ℤ) (j : Fin w.t) :
    MeasurableSet[localSpace field (w.cut k j).sites] (w.rejected u k j) :=
  (clean_measurable _ _ _).compl

lemma rejected_cell (k : ℤ) (hk : k ∈ b.cells) (j : Fin w.t) :
    MeasurableSet[localSpace field (b.span k k)] (w.rejected u k j) :=
  localSpace_mono ((w.cut k j).sites_sub.trans (w.cut_strip k hk j)) _ (w.rejected_local u k j)

lemma misses_local (k : ℤ) :
    MeasurableSet[localSpace field (b.span k k)] (w.misses u k) := by
  let _ : MeasurableSpace Sample := localSpace field (b.span k k)
  unfold misses
  split
  · rename_i hk
    exact MeasurableSet.iInter (w.rejected_cell u k hk)
  · exact MeasurableSet.empty

def fallback : Fin w.t := ⟨0,w.tpos⟩

def first (mask : Fin w.t → Bool) : Fin w.t :=
  let s := univ.filter (fun i => mask i = true)
  if h : s.Nonempty then s.min' h else w.fallback

lemma first_passes (mask : Fin w.t → Bool) {i : Fin w.t} (hi : mask i = true) :
    mask (w.first mask) = true := by
  let s := univ.filter (fun i => mask i = true)
  have h : s.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  unfold first
  rw [dite_eq_left h]
  exact (mem_filter.mp (s.min'_mem h)).2

open scoped Classical in
def outcomes (k : ℤ) (ω : Sample) (j : Fin w.t) : Bool :=
  if ω ∈ w.rejected u k j then false else true

lemma outcomes_local (k : ℤ) (hk : k ∈ b.cells) :
    Measurable[localSpace field (b.span k k)] (w.outcomes u k) := by
  let _ : MeasurableSpace Sample := localSpace field (b.span k k)
  apply Measurable.of_eval
  intro i
  unfold outcomes
  exact Measurable.ite (w.rejected_cell u k hk i) measurable_const measurable_const

lemma outcomes_true (k : ℤ) (ω : Sample) (j : Fin w.t) :
    w.outcomes u k ω j = true ↔ ω ∉ w.rejected u k j := by
  simp [outcomes]

namespace System

variable {w u} (D : w.System u mesh)

def choice (_D : w.System u mesh) (ω : Sample) : w.Choice := fun k =>
  if k ∈ b.cells then w.first (w.outcomes u k ω) else w.fallback

lemma choice_outside (k : ℤ) (hk : k ∉ b.cells) (ω : Sample) :
    D.choice ω k = w.fallback := by simp [choice,hk]

lemma choice_local (k : ℤ) :
    Measurable[localSpace field (b.span k k)] (fun ω => D.choice ω k) := by
  let _ : MeasurableSpace Sample := localSpace field (b.span k k)
  by_cases hk : k ∈ b.cells
  · simp only [choice,ite_eq_left hk]
    exact (measurable_of_countable w.first).comp (w.outcomes_local u k hk)
  · simp only [choice,ite_eq_right hk]
    exact measurable_const

lemma choice_clean {k : ℤ} (hk : k ∈ b.cells) {ω : Sample} (h : ω ∉ w.misses u k) :
    Clean (w.cut k (D.choice ω k)).sites 1 (2*(u^64)⁻¹) ω := by
  rw [misses,ite_eq_left hk,Set.mem_iInter] at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  have he := w.first_passes _ ((w.outcomes_true u k ω i).mpr hi)
  have hg := (w.outcomes_true u k ω _).mp he
  rw [choice,ite_eq_left hk]
  exact not_not.mp hg

end System

end Mbl.Heisenberg.Rotation.Windows
