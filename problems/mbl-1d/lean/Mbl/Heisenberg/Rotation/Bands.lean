module

public import Mbl.Heisenberg.Rotation.Volume

/-!
# Distances from the boundary bonds

A band consists of the sites of the first or last j cells together
with the adjacent exterior site. For an interval protruding from a band,
one can shorten the band until the two are disjoint, losing at most
the number of cells in the interval.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Finset Real Mbl.Intervals
open scoped Classical

variable {b : Grid} {M : Finset Span} {I : Span}

namespace Grid

def boundary (b : Grid) (e : Bool) := if e then b.right else b.x

def band (b : Grid) (e : Bool) (j : ℤ) :=
  if e then Icc (b.right-b.B*j+1) (b.right+1)
  else Icc b.x (b.x+b.B*j)

lemma band_mono (b : Grid) (e : Bool) {i j : ℤ} (h : i ≤ j) : b.band e i ⊆ b.band e j := by
  have hm := mul_le_mul_of_nonneg_left h (Int.natCast_nonneg b.B)
  cases e
  · exact Icc_subset_Icc le_rfl (add_le_add_right hm _)
  exact Icc_subset_Icc (by omega : b.right-b.B*j+1 ≤ b.right-b.B*i+1) le_rfl

lemma band_left (b : Grid) {j z : ℤ} :
    z ∈ b.band false j ↔ b.x ≤ z ∧ b.cell z ≤ j := by
  rw [b.cell_le_iff]
  exact mem_Icc

lemma band_right (b : Grid) {j z : ℤ} :
    z ∈ b.band true j ↔ b.n-j < b.cell z ∧ z ≤ b.right+1 := by
  simp only [band,ite_true,mem_Icc,lt_cell_iff,right,length,Nat.cast_mul,mul_sub]
  omega

theorem band_or_disjoint (b : Grid) (I : Span) (e : Bool) (j : ℤ) :
    I.sites b ⊆ b.band e j ∨
      ∃ k : ℤ, j-k ≤ I.len ∧ Disjoint (I.sites b) (b.band e k) := by
  cases e
  · by_cases hi : I.hi ≤ j
    · left
      intro z hz
      obtain ⟨hv,_,hm⟩ := Span.mem_sites.mp hz
      exact b.band_left.mpr ⟨(b.mem_volume.mp hv).1.le,hm.trans hi⟩
    right
    refine ⟨I.lo-1,by unfold Span.len; omega,disjoint_left.mpr ?_⟩
    intro z hz hm
    have := (Span.mem_sites.mp hz).2.1
    have := (b.band_left.mp hm).2
    omega
  by_cases hi : b.n-j < I.lo
  · left
    intro z hz
    obtain ⟨hv,hm,_⟩ := Span.mem_sites.mp hz
    exact b.band_right.mpr ⟨hi.trans_le hm,by have := (b.mem_volume.mp hv).2; omega⟩
  right
  refine ⟨b.n-I.hi,by unfold Span.len; omega,disjoint_left.mpr ?_⟩
  intro z hz hm
  have := (Span.mem_sites.mp hz).2.2
  have := (b.band_right.mp hm).1
  omega

end Grid

/-- The sum of the weights of rotations already performed. -/
def mass (M : Finset Span) := ∑ I ∈ M, exp (-(I.len:ℝ))

lemma mass_insert (h : I ∉ M) : mass (insert I M) = exp (-(I.len:ℝ)) + mass M :=
  sum_insert h

lemma mass_le (h : M ⊆ Span.all b) : mass M ≤ b.n := by
  have hv (I : Span) (hi : I ∈ M) := Span.mem_all.mp (h hi)
  have hz : 0 ∉ M.image Span.len := by
    intro hm
    obtain ⟨I,hi,he⟩ := mem_image.mp hm
    have := (hv I hi).len_pos
    omega
  have hs : ∑ k ∈ M.image Span.len, exp (-(k:ℝ)) ≤ 1 := by
    simpa using unit_sum (B := 1) le_rfl _ hz
  let f (I : Span) := (I.lo,I.len)
  have hi : Set.InjOn f M := by
    intro I hI J hJ he
    have := hv I hI
    have := hv J hJ
    simp only [f,Prod.mk.injEq,Span.len] at he
    unfold Span.Valid at *
    ext <;> omega
  have hm : M.image f ⊆ b.cells ×ˢ M.image Span.len := by
    intro z hz
    obtain ⟨I,hI,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hb,hc⟩ := hv I hI
    exact mem_product.mpr ⟨b.mem_cells.mpr ⟨ha,hb.trans hc⟩,mem_image_of_mem _ hI⟩
  refine (sum_le_sum_of_injOn (g := fun p : ℤ × ℕ => exp (-(p.2:ℝ))) f hi hm
    (fun _ _ => le_rfl) (fun _ _ _ => (exp_pos _).le)).trans ?_
  rw [sum_product]
  simp only [sum_const,nsmul_eq_mul,b.count_cells]
  exact mul_le_of_le_one_right (by positivity) hs

lemma count_le (h : M ⊆ Span.all b) : M.card ≤ b.n*b.n := by
  refine (card_le_card h).trans ?_
  unfold Span.all
  refine card_image_le.trans ((card_le_card (filter_subset _ _)).trans ?_)
  rw [card_product,b.count_cells]

end Mbl.Heisenberg.Rotation

