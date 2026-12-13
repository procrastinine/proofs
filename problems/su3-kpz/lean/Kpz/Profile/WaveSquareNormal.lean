module

public import Kpz.Profile.WaveSquareSections
public import Kpz.Profile.WaveUniformTransfer

/-!
# Two triangular descriptions of a split flag

A basis adapted to opposite flags is upper triangular with identity
diagonal blocks in the first coordinates and lower triangular in the
second. Reversing the blocks gives exactly the same conditions for its
inverse adjoint.
-/

@[expose] public section

noncomputable section

open Matrix OrderDual

namespace Kpz.Profile.UniformColour.Certificate.Angular.Groups

open Square.Rotation

variable {n t : ℕ} {P : Groups n t} {U V X : SquareMatrix n}

def reverseBlocks (P : Groups n t) : Groups n t where
  label i := (P.label i).rev
  peak i := P.peak i.rev
  section_eq b := by simp [P.section_eq]

lemma Normal.det_one (h : P.Normal U V X) : (Uᴴ*X).det = 1 := by
  rw [h.1.det_fintype]
  apply Finset.prod_eq_one
  intro b _
  have hb : (Uᴴ*X).toSquareBlock P.label b = 1 := by
    ext i j : 1
    change (Uᴴ * X) i.val j.val = _
    rw [h.2.2 i.val j.val (i.property.trans j.property.symm),Matrix.one_apply]
    exact if_congr Subtype.val_injective.eq_iff rfl rfl
  rw [hb,Matrix.det_one]

lemma Normal.invertible (h : P.Normal U V X) : X.det ≠ 0 := by
  intro he
  have hh := h.det_one
  rw [Matrix.det_mul,he,mul_zero] at hh
  exact zero_ne_one hh

lemma inverse_adjoint_coordinates (hu : Uᴴ * U = 1) (X : SquareMatrix n) :
    Uᴴ * X⁻¹ᴴ = (Uᴴ * X)⁻¹ᴴ := by
  rw [Matrix.mul_inv_rev,Matrix.inv_eq_right_inv hu,conjTranspose_mul]

lemma Normal.reverse (h : P.Normal U V X) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    P.reverseBlocks.Normal U V X⁻¹ᴴ := by
  rw [Normal,inverse_adjoint_coordinates hu,inverse_adjoint_coordinates hv]
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    have hh : P.label i < P.label j := Fin.rev_lt_rev.mp hij
    rw [conjTranspose_apply,upper_inverse h.1 hh,star_zero]
  · intro i j hij
    have hh : P.label j < P.label i := Fin.rev_lt_rev.mp hij
    have he : (toDual ∘ P.label) i < (toDual ∘ P.label) j := hh
    rw [conjTranspose_apply,upper_inverse h.2.1 he,star_zero]
  intro i j hij
  have h₁ := P.blocks_inverse h.1 (by rw [h.det_one]; exact one_ne_zero)
  have h₂ : P.blocks (Uᴴ * X)⁻¹ᴴ = 1 := by
    rw [blocks_adjoint,h₁,P.blocks_diagonal h.2.2,inv_one,conjTranspose_one]
  have hh : P.label i = P.label j := Fin.rev_injective hij
  rw [← Matrix.one_apply,← h₂,blocks,of_apply,ite_eq_left hh]

lemma Normal.past (h : P.Normal U V X) (b : Fin t) :
    plane (Section.select (P.upto b)) * (Uᴴ * (X * P.embed b)) = Uᴴ * (X * P.embed b) := by
  apply Section.fixed
  intro i hi j
  rw [← Matrix.mul_assoc,P.embed_mul,submatrix_apply]
  exact h.1 ((P.slot_label b j).trans_lt (lt_of_not_ge fun he => hi (P.upto_mem.mpr he)))

lemma Normal.future (h : P.Normal U V X) (b : Fin t) :
    (Section.select (P.prior b))ᴴ * (Vᴴ * (X * P.embed b)) = 0 := by
  ext i j : 1
  rw [Section.read,← Matrix.mul_assoc,P.embed_mul,submatrix_apply,Matrix.zero_apply]
  have hh := P.prior_mem.mp (Section.atSlot_mem (P.prior b) i)
  exact h.2.1 (show P.label (Section.atSlot (P.prior b) i) < P.label (P.slot b j)
    from hh.trans_eq (P.slot_label b j).symm)

lemma Normal.block (h : P.Normal U V X) (b : Fin t) :
    (P.embed b)ᴴ * (Uᴴ * (X * P.embed b)) = 1 := by
  ext i j : 1
  rw [P.embed_read,← Matrix.mul_assoc,P.embed_mul,submatrix_apply,id_eq,
    h.2.2 _ _ ((P.slot_label b i).trans (P.slot_label b j).symm),Matrix.one_apply]
  exact if_congr (P.slot_injective b).eq_iff rfl rfl

end Kpz.Profile.UniformColour.Certificate.Angular.Groups

