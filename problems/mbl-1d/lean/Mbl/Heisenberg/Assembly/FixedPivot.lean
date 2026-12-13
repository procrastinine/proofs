module

public import Mbl.Heisenberg.Assembly.Separate
public import Mbl.Heisenberg.Assembly.Partition

/-!
# Choosing a pivot at a fixed set of cuts

Start from one changed spin. If a control spin of the same core also
changes, that control field separates the two diagonal entries. Otherwise
the two configurations belong to the same sector and the local spectral
solution supplies a pivot in the active core.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Windows

open Finset Matrix Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {b : Grid} (w : Windows b) (σ : w.Choice) {k : ℤ}

lemma control_middle (hk : k ∈ b.cells) {p : ℤ} (hp : p ∈ w.control σ k) :
    ∃ l ∈ b.cells, p ∈ w.middle l (σ l) := by
  rw [control,controls] at hp
  obtain hp | hp := mem_union.mp hp
  · split at hp
    next h =>
      have hn := b.mem_cells.mp hk
      refine ⟨k-1,b.mem_cells.mpr ⟨by omega,by omega⟩,?_⟩
      rwa [middle,ite_eq_left (show k-1 < b.n by omega)]
    next => exact (notMem_empty _ hp).elim
  · exact ⟨k,hk,hp⟩

lemma nearby (hk : k ∈ b.cells) (i : ↥b.volume) (hi : i.val ∈ w.support σ k)
    {p : ℤ} (hp : p ∈ w.support σ k) : p ∈ b.around (b.cell i) R := by
  obtain ⟨_,hi₁,hi₂⟩ := b.mem_span.mp (w.support_span σ hk hi)
  obtain ⟨hv,ha,hb⟩ := b.mem_span.mp (w.support_span σ hk hp)
  exact b.mem_around.mpr ⟨hv,by unfold R; omega,by unfold R; omega⟩

namespace System

variable {w} {u : ℝ} {r : ℕ} {mesh : Mesh u r} (D : w.System u mesh)

theorem fixed_pivot (σ : w.Choice) (s t : Config b.volume) (i : ↥b.volume) (hi : s i ≠ t i)
    (A : Finset ℤ) (hA : ∀ k ∈ b.cells, w.touched σ s t k → w.support σ k ⊆ A) :
    ∃ p : Sample → ℤ, Measurable p ∧ ∀ x, D.goodOnSupport σ s t x →
      p x ∈ b.around (b.cell i) R ∧ ∀ y, D.goodOnSupport σ s t y → mesh.same b.volume x y →
        Real.exp (-D.K) * |x (p x)-y (p x)| ≤ |D.gap σ x s t - D.gap σ y s t| +
          Real.exp D.K * variation (A.erase (p x)) x y := by
  obtain ⟨l,hl,h⟩ := w.cover σ i.val i.property
  have hsup : i.val ∈ w.support σ l :=
    mem_union.mpr (h.imp id (fun hm => w.middle_controls l _ _ hm))
  have ht : w.touched σ s t l := ⟨i,hsup,hi⟩
  by_cases hc : ∀ z : ↥b.volume, z.val ∈ w.control σ l → s z = t z
  · have hI : i.val ∈ w.interior σ l :=
      (mem_union.mp hsup).resolve_right (fun hp => hi (hc i hp))
    let z := restrictConfig (w.controls_volume l hl (σ (l-1)) (σ l)) s
    let sol := D.sol l hl (σ (l-1)) (σ l) z
    have hne := restrict_diff (w.core_volume l hl (σ (l-1)) (σ l)) i hI hi
    obtain ⟨p,hp,hsep⟩ := sol.pivot _ _ hne
    have ha (x : Sample) (hx : D.goodOnSupport σ s t x) :
        x ∈ (w.problem u D.hu D.hB D.red l hl (σ (l-1)) (σ l) z).active := by
      rw [w.problem_active]
      exact (hx l hl ht hl).1
    refine ⟨p,hp,?_⟩
    intro x hx
    obtain ⟨hm,hg⟩ := hsep x (ha x hx) ((hx l hl ht hl).2 z)
    refine ⟨w.nearby σ hl i hsup (mem_union_left _ hm),?_⟩
    intro y hy hs
    refine D.core_separates σ s t x y hl ht hc hA hx hy hs hm ?_
    have he := hg y (ha y hy) ((hy l hl ht hl).2 z)
      (fun q hq => hs q (w.fields_volume l hl _ _ hq))
    have hz := restrict_eq (w.controls_volume l hl (σ (l-1)) (σ l)) hc
    unfold coreResponse coreEnergy
    rw [← hz]
    exact he
  · push Not at hc
    obtain ⟨p,hp,hd⟩ := hc
    obtain ⟨l',hl',hm⟩ := w.control_middle σ hl hp
    refine ⟨fun _ => p.val,measurable_const,fun x hx =>
      ⟨w.nearby σ hl i hsup (mem_union_right _ hp),?_⟩⟩
    exact fun y hy hs => D.middle_separates σ s t x y hl' p hm hd hA hx hy hs

end System

end Mbl.Heisenberg.Rotation.Windows
