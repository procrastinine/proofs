import Gacs.CutBits
import Gacs.ScoreCircuit
import Gacs.QuantumResolution

/-!
# The multiscale diagonal bound for two banks

We count the discrepancy bits along any leaf of a cover. Clearing the bits
touched by a gate leaves exactly the same count on both sides of each possible
matrix entry. The actual final counts are computed on the records.
-/

open Real Gacs.Smooth

noncomputable section

namespace Gacs.Hybrid

variable {X S Ω κ : Type*} {F : ℕ → Step X S}

namespace Wiring

variable (w : Wiring X S Ω F) (ξ : X → S)

def tally (i : ℕ) (a : Ω) (T : Finset (ℕ × X)) : ℝ := by
  classical
  exact ↑(T.filter fun p => p ∈ w.flags ξ i a).card

def clear (o i : ℕ) (a : Ω) (T : Finset (ℕ × X)) : ℝ := by
  classical
  exact ↑(T.filter fun p => p ∈ w.flags ξ i a ∧ o ∉ w.relevant p).card

theorem clear_eq {o : ℕ} {a b : Ω} {good : Prop} (hi : o < w.n) (hl : w.Legal o a b good) :
    w.clear ξ o (o+1) b = w.clear ξ o o a := by
  classical
  ext T
  unfold clear
  congr 2
  apply Finset.filter_congr
  intro p _
  exact and_congr_left (fun h => w.flags_next ξ hi hl (Or.inr h))

theorem tally_eq {o : ℕ} {a b : Ω} (hi : o < w.n) (hl : w.Legal o a b True) :
    w.tally ξ (o+1) b = w.tally ξ o a := by
  classical
  have he : w.flags ξ (o+1) b = w.flags ξ o a :=
    Set.ext fun _ => w.flags_next ξ hi hl (Or.inl trivial)
  ext T
  unfold tally
  congr 2
  exact Finset.filter_congr fun p _ => Set.ext_iff.mp he p

theorem tally_initial {a : Ω} (h : w.Starts ξ a) (T : Finset (ℕ × X)) :
    w.tally ξ 0 a T = 0 := by simp [tally, w.flags_zero ξ h]

end Wiring

namespace Experiment

variable [Fintype Ω] [DecidableEq Ω] {w : Wiring X S Ω F} {ξ : X → S}
  (e : Experiment w ξ) (C : Cover (Finset (ℕ × X)) κ)

theorem tally_gap (hc : ∀ o T, C.count o T = (e.records.degree T o:ℝ))
    (o i : ℕ) (a : Ω) :
    Gap C.family (C.count o) (w.tally ξ i a) (w.clear ξ o i a) := by
  classical
  intro T _
  have hd : e.records.degree T o = (T.filter fun p => o ∈ w.relevant p).card := rfl
  rw [Wiring.tally, Wiring.clear, hc, hd]
  constructor
  · exact Nat.cast_le.mpr (Finset.card_le_card (fun p hp =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2.1⟩))
  · rw [sub_le_iff_le_add, ← Nat.cast_add]
    apply Nat.cast_le.mpr
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro p hp
    obtain ⟨h,hp'⟩ := Finset.mem_filter.mp hp
    apply Finset.mem_union.mpr
    by_cases ho : o ∈ w.relevant p
    · exact Or.inl (Finset.mem_filter.mpr ⟨h,ho⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨h,hp',ho⟩)

def scores (hc : ∀ o T, C.count o T = (e.records.degree T o:ℝ)) :
    Scores e.c w.n C where
  raw := w.tally ξ
  before := fun o => w.clear ξ o o
  after := fun o => w.clear ξ o (o+1)
  gap_in := fun o _ a => e.tally_gap C hc o o a
  gap_out := fun o _ a => e.tally_gap C hc o (o+1) a
  actual := fun o ho a b he => w.clear_eq ξ ho (e.support o ho a b he)
  ideal o ho a b he := by
    have hl := e.reference o ho a b he
    exact ⟨w.clear_eq ξ ho hl, fun i _ => le_of_eq (congrFun (w.tally_eq ξ ho hl) i)⟩

theorem score_bound (hc : ∀ o T, C.count o T = (e.records.degree T o:ℝ))
    {A : ℝ} (hA : 0 < A) {J : ℕ} (hne : C.family.Nonempty)
    {s : ℝ} (hs : 0 < s) (hJ : ∀ o < w.n, C.level o < J ∧ s ≤ C.t (C.level o))
    (u b : ℕ → ℝ) (hu : ∀ o < w.n, 0 ≤ u o) (hb : ∀ o < w.n, 0 ≤ b o)
    (hub : ∀ o < w.n, (e.c.cost o:ℝ)^2 * (1+u o) ≤ b o*u o)
    {M : ℝ} (hM : ∀ i ∈ C.family, ∑ o ∈ Finset.range w.n, Scores.toll C u b o i ≤ M)
    (B : Set Ω) {l : ℕ} (he : ∀ a ∈ B, ∃ T ∈ C.family,
      l ≤ (by classical exact (T.filter fun p => p ∈ e.records.fails a).card : ℕ)) :
    ‖select B e.output‖^2 ≤ exp (s*(M + C.entropy A J - l)) := by
  classical
  apply (e.scores C hc).witness e.v (by exact_mod_cast e.initial.le)
    (fun a ha T _ => w.tally_initial ξ (e.starts a ha) T)
    hA hne hs hJ u b hu hb hub hM B
  intro a ha
  obtain ⟨T,hT,h⟩ := he a ha
  refine ⟨T,hT,?_⟩
  change (l:ℝ) ≤ w.tally ξ w.n a T
  unfold Wiring.tally
  simp only [w.flags_final]
  exact_mod_cast h

end Experiment
end Gacs.Hybrid
