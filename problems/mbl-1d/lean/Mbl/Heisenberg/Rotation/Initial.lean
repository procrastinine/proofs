module

public import Mbl.Heisenberg.Rotation.Pool

/-!
# The initial collection

Decompose each of the prepared interactions by the binary translation
between its row and column strings. Summing over the translations gives
the original operator. Only shifts in its assigned interval are retained.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Pool

open Finset Matrix
open scoped Classical

variable {b : Grid} {d : Data b} {F : Corrections b} {W T K Q : ℝ}
  {k : ℤ} {ω : Sample} {X : Tree b}

def leaves (b : Grid) (k : ℤ) : Pool b :=
  (univ.filter fun δ : Config b.volume => active b δ ⊆ (Span.initial b k).cells).image (Tree.leaf k)

def initial (b : Grid) : Pool b := b.cells.biUnion (leaves b)

lemma leaves_valid (hk : k ∈ b.cells) (hx : X ∈ leaves b k) :
    X.Valid ∧ X.span = Span.initial b k ∧ X.isInv = false ∧ X.step.len = 0 := by
  obtain ⟨δ,hδ,rfl⟩ := mem_image.mp hx
  exact ⟨.leaf hk (mem_filter.mp hδ).2,rfl,rfl,rfl⟩

lemma initial_valid (hx : X ∈ initial b) : X.Valid ∧ X.isInv = false ∧ X.step.len = 0 := by
  obtain ⟨k,hk,hx⟩ := mem_biUnion.mp hx
  obtain ⟨hv,_,hi,he⟩ := leaves_valid hk hx
  exact ⟨hv,hi,he⟩

lemma leaves_disjoint (b : Grid) : (↑b.cells : Set ℤ).PairwiseDisjoint (leaves b) := by
  intro k _ j _ hne
  refine disjoint_left.mpr fun X hx hy => ?_
  obtain ⟨_,_,rfl⟩ := mem_image.mp hx
  obtain ⟨_,_,he⟩ := mem_image.mp hy
  exact hne (Tree.leaf.inj he).1.symm

lemma leaves_op (hd : Prepared d W T K Q) (hk : k ∈ b.cells) :
    (leaves b k).op d F ω = d.P k ω := by
  have hp : Supported ((Span.initial b k).sites b) (d.P k ω) := by
    rw [Span.initial_sites]
    exact hd.P_support k hk ω
  ext s t
  rw [op,leaves,sum_image]
  · rw [Matrix.sum_apply,sum_filter,sum_eq_single_of_mem (xor s t) (mem_univ _)]
    · by_cases hs : active b (xor s t) ⊆ (Span.initial b k).cells
      · simp [hs,Tree.op_apply,Tree.shift,Tree.scalar]
      have he : d.P k ω s t = 0 := by
        by_contra hn
        apply hs
        intro j hj
        obtain ⟨i,hi,rfl⟩ := mem_active.mp hj
        by_contra hm
        have h₁ := hp.support s t hn i (fun h =>
          hm (Span.mem_cells.mpr (Span.mem_sites.mp (mem_filter.mp h).2).2))
        simp [xor,h₁] at hi
      simp [hs,he]
    intro δ _ hδ
    have hh : xor s δ ≠ t := mt (xor_eq_iff _ _ _).mp hδ
    split <;> simp [Tree.op_apply,Tree.shift,hh]
  · intro a _ c _ he
    exact (Tree.leaf.inj he).2

lemma initial_weighted (hd : Prepared d W T K Q) (f : Span → ℝ) :
    (initial b).weighted d F ω f =
      ∑ k ∈ b.cells, f (Span.initial b k) • d.P k ω := by
  rw [weighted,initial,sum_biUnion (leaves_disjoint b)]
  refine sum_congr rfl fun k hk => ?_
  rw [← leaves_op (F := F) hd hk,op,smul_sum]
  exact sum_congr rfl fun X hX => by rw [(leaves_valid hk hX).2.1]

lemma initial_op (hd : Prepared d W T K Q) : (initial b).op d F ω = d.perturbation ω := by
  rw [← weighted_one,initial_weighted hd]
  simp [Data.perturbation]

lemma initial_hermitian (hd : Prepared d W T K Q) : (initial b).Hermitian d F ω := by
  intro f
  rw [initial_weighted hd,star_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [star_smul,star_trivial,show star _ = _ from hd.P_selfAdjoint k hk ω]

lemma empty_auxiliary (b : Grid) : (∅ : Pool b).Auxiliary := by
  constructor <;> simp

end Mbl.Heisenberg.Rotation.Pool
