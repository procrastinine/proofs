module

public import Mbl.Heisenberg.Assembly.CutLayer

/-!
# The initial conjugation

The first layer acts on the interiors of the cuts, away from both
boundary bonds. Of the gates in the second layer, only the first one
can change the left boundary bond, and only the last one can change
the right boundary bond. This remains true inside any larger volume.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Windows.System

open Finset Matrix Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {b : Grid} {w : Windows b} {u : ℝ} {r : ℕ} {mesh : Mesh u r}
  (D : w.System u mesh)

open Collar

variable {Λ : Finset ℤ} (σ : w.Choice) (ω : Sample)

lemma left_extent (hk : 1 ∈ b.cells) :
    w.support σ 1 ⊆ Icc b.x (b.x+b.B*R) := by
  intro z hz
  obtain ⟨hv,_,hr⟩ := b.mem_span.mp (w.support_span σ hk hz)
  have hl := (b.mem_volume.mp hv).1
  have h := (b.cell_le_iff _ _).mp hr
  simp only [mem_Icc,R,Nat.cast_ofNat,mul_one] at h ⊢
  omega

lemma right_extent (hk : (b.n:ℤ) ∈ b.cells) :
    w.support σ b.n ⊆ Icc (b.right-b.B*R+1) (b.right+1) := by
  intro z hz
  obtain ⟨hv,hl,_⟩ := b.mem_span.mp (w.support_span σ hk hz)
  have hr := (b.mem_volume.mp hv).2
  have h := (b.lt_cell_iff ((b.n:ℤ)-2) z).mp (by omega)
  rw [mul_sub] at h
  rw [mem_Icc,Grid.right,Grid.length,Nat.cast_mul]
  rw [Grid.right,Grid.length,Nat.cast_mul] at hr
  unfold R
  norm_num
  omega

lemma left_bound (h : b.volume ⊆ Λ) :
    Supported (Icc b.x (b.x+b.B*R))
      (coords (embed h (D.coreLayer σ ω).product) (exchange Λ b.x)) := by
  have hk : 1 ∈ b.cells := b.mem_cells.mpr ⟨le_rfl,by exact_mod_cast b.npos⟩
  rw [Layer.embed_product,Layer.single _ hk]
  · have hs := ((D.gate_support_core σ ω _ hk).embed h).mono (left_extent σ hk)
    have he : Supported (Icc b.x (b.x+b.B*R)) (exchange Λ b.x) := by
      apply (exchange_supported _ _).mono
      intro z hz
      have := b.Bpos
      simp only [mem_insert,mem_singleton,mem_Icc,R,Nat.cast_ofNat] at hz ⊢
      omega
    exact (hs.star.mul he).mul hs
  intro k hk' hne
  apply ((D.gate_support_core σ ω k hk').embed h).commute (exchange_supported _ _)
  apply disjoint_left.mpr
  intro z hz he
  have := w.support_left_boundary σ hk' hne hz
  simp only [mem_insert,mem_singleton] at he
  omega

lemma right_bound (h : b.volume ⊆ Λ) :
    Supported (Icc (b.right-b.B*R+1) (b.right+1))
      (coords (embed h (D.coreLayer σ ω).product) (exchange Λ b.right)) := by
  have hk : (b.n:ℤ) ∈ b.cells := b.mem_cells.mpr ⟨by exact_mod_cast b.npos,le_rfl⟩
  rw [Layer.embed_product,Layer.single _ hk]
  · have hs := ((D.gate_support_core σ ω _ hk).embed h).mono (right_extent σ hk)
    have he : Supported (Icc (b.right-b.B*R+1) (b.right+1)) (exchange Λ b.right) := by
      apply (exchange_supported _ _).mono
      intro z hz
      have := b.Bpos
      simp only [mem_insert,mem_singleton,mem_Icc,R,Nat.cast_ofNat] at hz ⊢
      omega
    exact (hs.star.mul he).mul hs
  intro k hk' hne
  apply ((D.gate_support_core σ ω k hk').embed h).commute (exchange_supported _ _)
  apply disjoint_left.mpr
  intro z hz he
  have := w.support_right_boundary σ hk' hne hz
  simp only [mem_insert,mem_singleton] at he
  omega

lemma CutBasis.boundary {D : w.System u mesh} {σ : w.Choice} {ω : Sample}
    (C : D.CutBasis σ ω) (h : b.volume ⊆ Λ) (x : ℤ) (hx : x = b.x ∨ x = b.right) :
    coords (embed h C.gates.product) (exchange Λ x) = exchange Λ x := by
  rw [Layer.embed_product]
  apply Layer.fixed
  intro k hk
  apply ((C.support k hk).embed h).commute (exchange_supported _ _)
  apply disjoint_left.mpr
  intro z hz he
  have := w.cut_boundary hk (σ k) (cutSites_sub σ k hz)
  simp only [mem_insert,mem_singleton] at he
  omega

theorem initial (hg : ∀ k ∈ b.cells, D.good σ k ω) :
    ∃ U : Op b.volume, U ∈ unitary (Op b.volume) ∧ Commute U b.total ∧
      coords U ((u^4096)⁻¹ • H b.volume (u^4096) ω) =
        realDiag (D.diagonal σ ω) + (∑ k ∈ b.cells, D.P σ k ω) ∧
      ∀ (Λ : Finset ℤ) (h : b.volume ⊆ Λ),
        Supported (Icc b.x (b.x+b.B*R)) (coords (embed h U) (exchange Λ b.x)) ∧
        Supported (Icc (b.right-b.B*R+1) (b.right+1))
          (coords (embed h U) (exchange Λ b.right)) := by
  obtain ⟨C⟩ := D.exists_cutBasis σ ω hg
  let L := D.coreLayer σ ω
  refine ⟨C.gates.product * L.product,mul_mem C.gates.unitary L.unitary,?_,?_,?_⟩
  · rw [b.total_eq]
    exact C.gates.conserve.mul_left L.conserve
  · rw [coords_compose,C.transform]
    exact D.after_transform σ ω hg
  · intro Λ h
    rw [map_mul,coords_compose,coords_compose,C.boundary h b.x (.inl rfl),
      C.boundary h b.right (.inr rfl)]
    exact ⟨D.left_bound σ ω h,D.right_bound σ ω h⟩

end Mbl.Heisenberg.Rotation.Windows.System
