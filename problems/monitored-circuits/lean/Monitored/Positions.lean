module

public import Monitored.Scales

/-!
# Locations of selected bonds in a schedule

The metric on the rows is the maximum of height difference
and spatial separation. Inserting the pair of a new row costs
the two factors used in the schedule estimate.
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Monitored.Row

variable {E : Type*}

def Distance.stack (d : Distance E) : Distance (ℕ × E) where
  δ x y := max ((x.1 - y.1) + (y.1 - x.1)) (d.δ x.2 y.2)
  refl x := by simp [d.refl]
  symm x y := by rw [add_comm, d.symm]
  tri x y z := by
    have h := d.tri x.2 y.2 z.2
    omega

variable [DecidableEq E]

def marks : Pattern E → Finset (ℕ × E)
  | [] => ∅
  | none::l => marks l
  | some (x,y)::l => insert (l.length,y) (insert (l.length,x) (marks l))

theorem mark_lt {l : Pattern E} {z : ℕ × E} (h : z ∈ marks l) : z.1 < l.length := by
  induction l with
  | nil => simp [marks] at h
  | cons c l ih =>
    rw [List.length_cons]
    rcases c with _ | ⟨x,y⟩
    · exact Nat.lt_succ_of_lt (ih h)
    · simp only [marks, mem_insert] at h
      rcases h with rfl | rfl | h
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (ih h)

namespace Distance

variable (d : Distance E) (p : Decay) (N : ℕ)

theorem exposure_mark (h : ℕ) (l : Pattern E) (x : E) {z : ℕ × E} (hz : z ∈ marks l) :
    p.q (max (h + (l.length - 1 - z.1)) (d.δ z.2 x)) ≤ exposure (p.kernel d.δ) h l x := by
  induction l generalizing h with
  | nil => simp [marks] at hz
  | cons c l ih =>
    have h' (he : z ∈ marks l) :
        p.q (max (h + ((c::l).length - 1 - z.1)) (d.δ z.2 x)) ≤
          exposure (p.kernel d.δ) (h+1) l x := by
      have hh := mark_lt he
      rw [show h + ((c::l).length - 1 - z.1) = h+1 + (l.length - 1 - z.1) by
        rw [List.length_cons]; omega]
      exact ih (h+1) he
    rcases c with _ | ⟨u,v⟩
    · exact h' hz
    · simp only [marks, mem_insert] at hz
      rw [exposure]
      rcases hz with rfl | rfl | hz
      · simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_self, add_zero]
        exact (le_max_right _ _).trans (le_max_left _ _)
      · simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_self, add_zero]
        exact (le_max_left _ _).trans (le_max_left _ _)
      · exact (h' hz).trans (le_max_right _ _)

theorem mark_profile (l : Pattern E) (x : E) {z : ℕ × E} (hz : z ∈ marks l) :
    p.q (d.stack.δ (l.length,x) z) ≤ profile (p.kernel d.δ) (p.q N) l x := by
  have ht := d.exposure_mark p 1 l x hz
  have h₁ := mark_lt hz
  have h₂ : d.stack.δ (l.length,x) z =
      max (1 + (l.length - 1 - z.1)) (d.δ z.2 x) := by
    simp only [stack, d.symm x]
    omega
  rw [h₂]
  exact ht.trans (le_add_of_nonneg_left (p.pos _))

theorem first_mark (l : Pattern E) (x : E) :
    p.q (d.stack.nearest N (marks l) (l.length,x)) ≤ profile (p.kernel d.δ) (p.q N) l x := by
  rcases d.stack.attained N (marks l) (l.length,x) with he | ⟨z,hz,he⟩
  · rw [he]
    exact le_add_of_nonneg_right (exposure_nonneg _ _ _ _)
  · rw [← he]
    exact d.mark_profile p N l x hz

theorem next_mark (l : Pattern E) (x y : E) :
    p.q (d.stack.nearest N (insert (l.length,x) (marks l)) (l.length,y)) ≤
      profile (p.kernel d.δ) (p.q N) l y + p.kernel d.δ 0 x y := by
  rcases d.stack.attained N (insert (l.length,x) (marks l)) (l.length,y)
    with he | ⟨z,hz,he⟩
  · rw [he]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (exposure_nonneg _ _ _ _)) (p.pos _)
  · rw [← he]
    rcases mem_insert.mp hz with rfl | hm
    · apply le_add_of_nonneg_of_le (profile_nonneg (p.pos _) _ _ _)
      simp [stack, Decay.kernel, d.symm y]
    · exact le_add_of_le_of_nonneg (d.mark_profile p N l y hm) (p.pos _)

theorem cost_pattern (a : Scales) {s : Finset E} {i : ℕ} {l : Pattern E}
    (hl : l ∈ patterns s i) :
    d.stack.weight a N (marks l) ≤ armWeight (a.decay.kernel d.δ) (a.decay.q N) l := by
  induction i generalizing l with
  | zero =>
    simp [patterns] at hl
    simp [hl,marks,armWeight,weight_empty]
  | succ i ih =>
    obtain ⟨c,hc,l,hl',rfl⟩ := (mem_iff_cons s i l).mp hl
    rcases c with _ | ⟨x,y⟩
    · exact ih (l := l) hl'
    have hxy := ((pair_mem x y).mp hc).2.2
    have hx : (l.length,x) ∉ marks l := fun h => absurd (mark_lt h) (lt_irrefl _)
    have hy : (l.length,y) ∉ insert (l.length,x) (marks l) := by
      have hn : (l.length,y) ∉ marks l := fun h => absurd (mark_lt h) (lt_irrefl _)
      simp [hn, hxy.symm]
    have hi := ih hl'
    have h₁ := (d.stack.weight_insert a N (marks l) hx).trans
      (mul_le_mul hi (d.first_mark a.decay N l x) (a.decay.pos _)
        (armWeight_nonneg (fun _ _ _ => a.decay.pos _) (a.decay.pos _) l))
    rw [marks, armWeight, ← mul_assoc]
    exact (d.stack.weight_insert a N _ hy).trans
      (mul_le_mul h₁ (d.next_mark a.decay N l x y) (a.decay.pos _)
        ((d.stack.weight_pos a N _).le.trans h₁))

end Distance

end Monitored.Row
