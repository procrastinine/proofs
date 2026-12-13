module

public import Kpz.Profile.WaveSquareOblique

/-!
# Coordinate subspaces of a block flag

The labels of the columns need not be consecutive in the ambient
basis. We form the flag by selecting columns with smaller labels.
Each step splits into the preceding subspace and the indicated block.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexOrder

namespace Kpz.Profile.UniformColour.Certificate.Angular.Groups

open Square.Rotation

variable {n k t : ℕ}

namespace Section

def atSlot (s : Finset (Fin n)) (j : Fin s.card) : Fin n :=
  ((Finset.equivFinOfCardEq (show s.card = s.card from rfl)).symm j).val

lemma atSlot_mem (s : Finset (Fin n)) (j : Fin s.card) : atSlot s j ∈ s :=
  ((Finset.equivFinOfCardEq (show s.card = s.card from rfl)).symm j).property

lemma exists_slot {s : Finset (Fin n)} {i : Fin n} (hi : i ∈ s) : ∃ j, atSlot s j = i :=
  let e := Finset.equivFinOfCardEq (show s.card = s.card from rfl)
  ⟨e ⟨i,hi⟩,congrArg Subtype.val (e.symm_apply_apply ⟨i,hi⟩)⟩

lemma injective (s : Finset (Fin n)) : Function.Injective (atSlot s) :=
  fun _ _ h => (Finset.equivFinOfCardEq (show s.card = s.card from rfl)).symm.injective
    (Subtype.ext h)

def select (s : Finset (Fin n)) : Matrix (Fin n) (Fin s.card) ℂ :=
  (1 : SquareMatrix n).submatrix id (atSlot s)

lemma isometry (s : Finset (Fin n)) : (select s)ᴴ * select s = 1 := by
  rw [select,conjTranspose_submatrix,← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    Matrix.conjTranspose_one,Matrix.one_mul,submatrix_one _ (injective s)]

lemma read (s : Finset (Fin n)) (Y : Matrix (Fin n) (Fin k) ℂ) (i j) :
    ((select s)ᴴ * Y) i j = Y (atSlot s i) j := by
  simp [select,Matrix.mul_apply,Matrix.one_apply]

lemma zero_row {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) (j : Fin s.card) :
    select s i j = 0 := by
  have h : i ≠ atSlot s j := fun h => hi (h.symm ▸ atSlot_mem s j)
  exact Matrix.one_apply_ne h

lemma out {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s)
    (Y : Matrix (Fin s.card) (Fin k) ℂ) (j) :
    (select s * Y) i j = 0 := by
  simp only [Matrix.mul_apply,zero_row hi,zero_mul,Finset.sum_const_zero]

lemma fixed {s : Finset (Fin n)} {Y : Matrix (Fin n) (Fin k) ℂ}
    (hy : ∀ i, i ∉ s → ∀ j, Y i j = 0) : plane (select s) * Y = Y := by
  ext i j : 1
  by_cases hi : i ∈ s
  · obtain ⟨q,rfl⟩ := exists_slot hi
    rw [← read s (plane (select s) * Y) q j,plane,← Matrix.mul_assoc,← Matrix.mul_assoc,isometry,Matrix.one_mul,read]
  · rw [plane,Matrix.mul_assoc,out hi,hy i hi]

end Section

variable (P : Groups n t)

def prior (b : Fin t) := Finset.univ.filter fun i => P.label i < b

def upto (b : Fin t) := Finset.univ.filter fun i => P.label i ≤ b

lemma prior_mem {b : Fin t} {i : Fin n} : i ∈ P.prior b ↔ P.label i < b := by simp [prior]

lemma upto_mem {b : Fin t} {i : Fin n} : i ∈ P.upto b ↔ P.label i ≤ b := by simp [upto]

lemma step_card (b : Fin t) : (P.upto b).card = (P.prior b).card + P.width b := by
  have he : P.upto b = P.prior b ∪ P.block b := by
    ext i
    simp [upto,prior,block,le_iff_lt_or_eq]
  have hd : Disjoint (P.prior b) (P.block b) := by
    apply Finset.disjoint_left.mpr
    intro i h₁ h₂
    exact (P.prior_mem.mp h₁).ne (Finset.mem_filter.mp h₂).2
  rw [he,Finset.card_union_of_disjoint hd]
  rfl

lemma embed_read (b : Fin t) (Y : Matrix (Fin n) (Fin k) ℂ) (i j) :
    ((P.embed b)ᴴ * Y) i j = Y (P.slot b i) j := by
  simp [embed,Matrix.mul_apply,Matrix.one_apply]

lemma embed_fixed (b : Fin t) : plane (Section.select (P.upto b)) * P.embed b = P.embed b := by
  apply Section.fixed
  intro i hi j
  apply Matrix.one_apply_ne
  intro h
  apply hi
  exact P.upto_mem.mpr ((congrArg P.label h).trans (P.slot_label b j)).le

end Kpz.Profile.UniformColour.Certificate.Angular.Groups

