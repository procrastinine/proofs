module

public import Mbl.Heisenberg.Assembly.Samples

/-!
# Where the core operators act

The core can meet the cell before its own and its own cell. The same
two cells contain both full neighboring cuts. The east term of the left
cut and the west term of the right cut fit on the active core plus the
adjoining controls. Each meets controls from only its own cut.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Windows

open Finset

variable {b : Grid} (w : Windows b) (k : ℤ) (hk : k ∈ b.cells) (i j : Fin w.t)

lemma previous_bound :
    b.x + b.B*(k-1-1) < (w.cut (k-1) i).a ∧
      (w.cut (k-1) i).a + 3*w.m+1 ≤ b.x + b.B*(k-1) := w.cut_bounds (k-1) i

include hk

lemma left_bounds :
    b.x ≤ w.leftEnd k i ∧ b.x+b.B*(k-1-1) ≤ w.leftEnd k i ∧
      w.leftEnd k i ≤ b.x+b.B*(k-1) := by
  have hh := b.mem_cells.mp hk
  rw [leftEnd]
  split
  next hl =>
    have hp : 0 ≤ (b.B:ℤ)*(k-1-1) := mul_nonneg (by positivity) (by omega)
    have := w.previous_bound k i
    omega
  next hl =>
    have he : k = 1 := by omega
    subst k
    simp

lemma right_bounds :
    b.x+b.B*(k-1) < w.rightEnd k j ∧ w.rightEnd k j ≤ b.x+b.B*k ∧
      w.rightEnd k j ≤ b.right := by
  have hh := b.mem_cells.mp hk
  have hb := mul_le_mul_of_nonneg_left hh.2 (show 0 ≤ (b.B:ℤ) by positivity)
  have he : b.right = b.x + b.B*(b.n:ℤ) := by simp [Grid.right,Grid.length]
  rw [rightEnd]
  split
  next hr =>
    have := w.cut_bounds k j
    omega
  next hr =>
    have hk' : k = b.n := by omega
    have hp := b.Bpos
    rw [he,hk']
    constructor
    · rw [mul_sub,mul_one]
      omega
    · exact ⟨le_rfl,le_rfl⟩

lemma core_inside : w.core k i j ⊆ b.span (k-1) k := by
  intro z hz
  have hl := w.left_bounds k hk i
  have hr := w.right_bounds k hk j
  rw [core,mem_Ioc] at hz
  rw [Grid.mem_span,Grid.mem_volume,b.cell_le_iff]
  have hc := (b.lt_cell_iff (k-1-1) z).mpr (by omega)
  omega

theorem fields_inside : w.fields k i j ⊆ b.span (k-1) k := by
  rw [fields]
  refine union_subset (union_subset (w.core_inside k hk i j) ?_) ?_
  · split
    next h =>
      have hp : k-1 ∈ b.cells := b.mem_cells.mpr
        ⟨by omega,by have := (b.mem_cells.mp hk).2; omega⟩
      refine (w.cut (k-1) i).sites_sub.trans ((w.cut_strip _ hp i).trans ?_)
      intro z hz
      obtain ⟨hv,hl,hr⟩ := b.mem_span.mp hz
      exact b.mem_span.mpr ⟨hv,by omega,by omega⟩
    · exact empty_subset _
  · split
    · refine (w.cut k j).sites_sub.trans ((w.cut_strip _ hk j).trans ?_)
      intro z hz
      obtain ⟨hv,hl,hr⟩ := b.mem_span.mp hz
      exact b.mem_span.mpr ⟨hv,by omega,by omega⟩
    · exact empty_subset _

lemma fields_around : w.fields k i j ⊆ b.around k 1 := by
  apply (w.fields_inside k hk i j).trans
  intro z hz
  obtain ⟨hv,hl,hr⟩ := b.mem_span.mp hz
  exact b.mem_around.mpr ⟨hv,by omega,by omega⟩

lemma fields_volume : w.fields k i j ⊆ b.volume :=
  (w.fields_inside k hk i j).trans (fun _ hz => (b.mem_span.mp hz).1)

lemma core_volume : w.core k i j ⊆ b.volume :=
  (w.core_fields k i j).trans (w.fields_volume k hk i j)

lemma support_volume : w.core k i j ∪ w.controls k i j ⊆ b.volume :=
  (w.subset_fields k i j).trans (w.fields_volume k hk i j)

lemma fields_card : (w.fields k i j).card ≤ 2*b.B := by
  refine (card_le_card (w.fields_inside k hk i j)).trans
    ((b.span_card _ _ (by omega)).trans ?_)
  rw [show (k-(k-1)+1).toNat = 2 by omega,mul_comm]

lemma east_sub (h : 1 < k) : (w.cut (k-1) i).east ⊆ w.core k i j ∪ w.controls k i j := by
  intro z hz
  have hl := w.previous_bound k i
  have hr := w.right_bounds k hk j
  simp only [Cut.east,mem_Icc,cut_width] at hz
  by_cases he : z ≤ (w.cut (k-1) i).a+2*w.m
  · apply mem_union_right
    apply mem_union_left
    rw [ite_eq_left h,Cut.mid,mem_Ioc,cut_width]
    omega
  · apply mem_union_left
    rw [core,mem_Ioc,leftEnd,ite_eq_left h]
    omega

lemma west_sub (h : k < b.n) : (w.cut k j).west ⊆ w.core k i j ∪ w.controls k i j := by
  intro z hz
  have hl := w.left_bounds k hk i
  have hr := w.cut_bounds k j
  simp only [Cut.west,mem_Icc,cut_width] at hz
  by_cases he : z ≤ (w.cut k j).a+w.m
  · apply mem_union_left
    rw [core,mem_Ioc,rightEnd,ite_eq_left h]
    omega
  · apply mem_union_right
    apply mem_union_right
    rw [ite_eq_left h,Cut.mid,mem_Ioc,cut_width]
    omega

omit hk

lemma east_control (h : 1 < k) {z : ℤ} (hz : z ∈ w.controls k i j)
    (he : z ∈ (w.cut (k-1) i).east) : z ∈ (w.cut (k-1) i).mid := by
  rw [controls,ite_eq_left h] at hz
  rcases mem_union.mp hz with hz | hz
  · exact hz
  have hl := w.previous_bound k i
  have hr := w.cut_bounds k j
  split at hz
  · simp only [Cut.east,Cut.mid,mem_Icc,mem_Ioc,cut_width] at he hz
    omega
  · exact (notMem_empty _ hz).elim

lemma west_control (h : k < b.n) {z : ℤ} (hz : z ∈ w.controls k i j)
    (he : z ∈ (w.cut k j).west) : z ∈ (w.cut k j).mid := by
  rw [controls,ite_eq_left h] at hz
  rcases mem_union.mp hz with hz | hz
  · have hl := w.previous_bound k i
    have hr := w.cut_bounds k j
    split at hz
    · simp only [Cut.west,Cut.mid,mem_Icc,mem_Ioc,cut_width] at he hz
      omega
    · exact (notMem_empty _ hz).elim
  · exact hz

lemma untouched_sub : w.untouched k i j ⊆ w.core k i j := by
  intro z hz
  simp only [untouched,mem_Icc,core,mem_Ioc,leftEnd,rightEnd] at hz ⊢
  split_ifs at * <;> omega

end Mbl.Heisenberg.Rotation.Windows
