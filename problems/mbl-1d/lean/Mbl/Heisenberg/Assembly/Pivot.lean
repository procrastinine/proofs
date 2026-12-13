module

public import Mbl.Heisenberg.Assembly.FixedPivot

/-!
# A measurable pivot for sample-dependent cuts

Only the choices from zero through the last cell can affect a core.
There are finitely many such lists, so their individual measurable
pivots can be combined by a measurable selection. The comparison is
made for two samples selecting the same list.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Windows

open Finset Matrix Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {b : Grid} (w : Windows b)

abbrev Choices := ↥(Icc (0:ℤ) b.n) → Fin w.t

def choices (σ : w.Choice) : w.Choices := fun l => σ l

def extend (d : w.Choices) : w.Choice :=
  fun l => if h : l ∈ Icc (0:ℤ) b.n then d ⟨l,h⟩ else ⟨0,w.tpos⟩

lemma choices_eq (σ : w.Choice) (l : ℤ) (hl : l ∈ b.cells) :
    w.extend (w.choices σ) (l-1) = σ (l-1) ∧ w.extend (w.choices σ) l = σ l := by
  have hn := b.mem_cells.mp hl
  have h₁ : l-1 ∈ Icc (0:ℤ) b.n := mem_Icc.mpr ⟨by omega,by omega⟩
  have h₂ : l ∈ Icc (0:ℤ) b.n := mem_Icc.mpr ⟨by omega,by omega⟩
  simp only [extend,choices,dite_eq_left h₁,dite_eq_left h₂,and_self]

namespace System

variable {w} {u : ℝ} {r : ℕ} {mesh : Mesh u r} (D : w.System u mesh)

lemma good_choices (σ : w.Choice) (l : ℤ) (hl : l ∈ b.cells) (x : Sample) (h : D.good σ l x) :
    D.good (w.extend (w.choices σ)) l x := by
  obtain ⟨he,he'⟩ := w.choices_eq σ l hl
  unfold good
  rw [he,he']
  exact h

lemma diagonal_choices (σ : w.Choice) (x : Sample) (s : Config b.volume) :
    D.diagonal (w.extend (w.choices σ)) x s = D.diagonal σ x s := by
  refine sum_congr rfl fun l hl => ?_
  obtain ⟨he,he'⟩ := w.choices_eq σ l hl
  rw [E,E,he,he']

lemma gap_choices (σ : w.Choice) (x : Sample) (s t : Config b.volume) :
    D.gap (w.extend (w.choices σ)) x s t = D.gap σ x s t := by
  rw [gap,gap,D.diagonal_choices,D.diagonal_choices]

lemma good_on_window (σ : w.Choice) (s t : Config b.volume) {j k : ℤ}
    (hst : ∀ z : ↥b.volume, s z ≠ t z → z.val ∈ b.span j k)
    (x : Sample) (hx : ∀ l ∈ b.cells, j-2*R ≤ l → l ≤ k+2*R → D.good σ l x) :
    D.goodOnSupport (w.extend (w.choices σ)) s t x := by
  intro l hl ht
  have h := w.touched_inside (w.extend (w.choices σ)) s t hl hst ht
  exact D.good_choices σ l hl x (hx l hl (by unfold R; omega) (by unfold R; omega))

theorem pivot (σ : Sample → w.Choice)
    (hσ : ∀ l, Measurable[localSpace field (b.span l l)] (fun x => σ x l))
    (s t : Config b.volume) (i : ↥b.volume) (j k : ℤ) (hi : s i ≠ t i)
    (hst : ∀ z : ↥b.volume, s z ≠ t z → z.val ∈ b.span j k) :
    ∃ p : Sample → ℤ, Measurable p ∧ ∀ x,
      (∀ l ∈ b.cells, j-2*R ≤ l → l ≤ k+2*R → D.good (σ x) l x) →
      p x ∈ b.around (b.cell i) R ∧ ∀ y,
        (∀ l ∈ b.cells, j-2*R ≤ l → l ≤ k+2*R → D.good (σ y) l y) →
        mesh.same b.volume x y → σ x = σ y →
        Real.exp (-D.K) * |x (p x)-y (p x)| ≤ |D.gap (σ x) x s t - D.gap (σ y) y s t| +
          Real.exp D.K * ∑ q ∈ (b.span (j-2*R) (k+2*R)).erase (p x), |x q-y q| := by
  choose p hp h using fun d : w.Choices =>
    D.fixed_pivot (w.extend d) s t i hi (b.span (j-2*R) (k+2*R))
      (fun _ hl ht => w.touched_support _ s t hl hst ht)
  have hm : Measurable (fun x => w.choices (σ x)) :=
    Measurable.of_eval fun l => (hσ l.val).mono (localSpace_le field_le _) le_rfl
  refine ⟨fun x => p (w.choices (σ x)) x,select_measurable p hm hp,?_⟩
  intro x hx
  obtain ⟨hp',hsep⟩ := h (w.choices (σ x)) x (D.good_on_window _ s t hst x hx)
  refine ⟨hp',?_⟩
  intro y hy hs he
  have hy' := D.good_on_window _ s t hst y hy
  rw [← he] at hy' ⊢
  have hf := hsep y hy' hs
  rw [D.gap_choices,D.gap_choices] at hf
  exact hf

end System

end Mbl.Heisenberg.Rotation.Windows
