module

public import Mbl.LateTime.Resonance

/-!
# Quantitative separation of transition frequencies

Pair sums have multiplicity at most two because the indices can be
interchanged. Ordered nonconstant transition frequencies are simple.
Scalar shifts have no effect and a bounded correction to each level
can cost at most four times its size in the separation.
-/

@[expose] public section
noncomputable section

open Finset

namespace Mbl.LateTime

variable {ι : Type*} {E : ι → ℝ} {δ : ℝ}

def PairGap (E : ι → ℝ) (δ : ℝ) : Prop :=
  ∀ i j k l, ¬ ((i = j ∧ k = l) ∨ (i = l ∧ k = j)) →
    δ ≤ |(E i + E k) - (E j + E l)|

namespace PairGap

theorem nonresonant (h : PairGap E δ) (hδ : 0 < δ) : Nonresonant E := by
  intro i j k l he
  by_contra hn
  exact hδ.not_ge (by simpa only [he, sub_self, abs_zero] using h i j k l hn)

theorem sum_separation (h : PairGap E δ) (a b : ι × ι)
    (hne : E a.1 + E a.2 ≠ E b.1 + E b.2) :
    δ ≤ |(E a.1 + E a.2) - (E b.1 + E b.2)| := by
  apply h
  rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩)
  · exact hne (by rw [h₁,h₂])
  · exact hne (by rw [h₁,h₂, add_comm])

theorem sum_multiplicity [Fintype ι] (h : PairGap E δ) (hδ : 0 < δ) (a : ι × ι) :
    (univ.filter (fun b : ι × ι => E b.1 + E b.2 = E a.1 + E a.2)).card ≤ 2 := by
  classical
  have hs : (univ.filter (fun b : ι × ι => E b.1 + E b.2 = E a.1 + E a.2)) ⊆
      ({a, a.swap} : Finset (ι × ι)) := by
    intro b hb
    have hh := h.nonresonant hδ b.1 a.1 b.2 a.2 (mem_filter.mp hb).2
    rw [mem_insert, mem_singleton]
    exact hh.imp (fun w => Prod.ext w.1 w.2) (fun w => Prod.ext w.1 w.2)
  exact (card_le_card hs).trans (by simpa using card_insert_le a ({a.swap} : Finset _))

theorem difference_separation (h : PairGap E δ) (i j k l : ι) (hij : i ≠ j)
    (hne : (i,j) ≠ (k,l)) : δ ≤ |(E i - E j) - (E k - E l)| := by
  rw [show E i - E j - (E k - E l) = E i + E l - (E j + E k) by ring]
  exact h i j l k (fun hh => hh.elim
    (fun a => hij a.1) (fun a => hne (Prod.ext a.1 a.2.symm)))

theorem mono (h : PairGap E δ) {d : ℝ} (hd : d ≤ δ) : PairGap E d :=
  fun i j k l hn => hd.trans (h i j k l hn)

theorem corrected (h : PairGap E δ) {ε : ℝ} {e : ι → ℝ} (he : ∀ i, |e i| ≤ ε) (b : ℝ) :
    PairGap (fun i => E i + b + e i) (δ - 4 * ε) := by
  intro i j k l hn
  have hh := h i j k l hn
  rw [le_abs] at hh ⊢
  have hi := abs_le.mp (he i)
  have hj := abs_le.mp (he j)
  have hk := abs_le.mp (he k)
  have hl := abs_le.mp (he l)
  rcases hh with hh | hh
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

end PairGap

end Mbl.LateTime
