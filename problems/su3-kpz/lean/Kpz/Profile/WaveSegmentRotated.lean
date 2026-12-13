import Kpz.Profile.WaveSegmentWindow

/-!
# A uniform test direction in a flag quotient
-/

noncomputable section

open Matrix MeasureTheory Real
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

open Angular Angular.RankOne

open scoped ComplexOrder

namespace Portion

variable {n k r l a : ℕ} {U V : Group n} {A : Operator n} {W : Matrix (Fin n) (Fin k) ℂ}

lemma supported_plane (hW : Wᴴ * W = 1) (x : Fin k → ℂ) :
    plane W *ᵥ W *ᵥ x = W *ᵥ x := by
  rw [plane,← mulVec_mulVec,mulVec_mulVec x Wᴴ,hW,one_mulVec]

lemma slide (U : Group n) (hl : l ≤ n) (hr : r ≤ n) (hlr : l ≤ r)
    (he : plane W = layer U hl hr)
    {J : Matrix (Fin n) (Fin a) ℂ} (hJ : Complementary J W) (G : Group k) :
    screen ((hJ.insert G)*U).val hl = screen U.val hl := by
  have he' : W*Wᴴ*(columns U.val hl) = 0 := by
    have hp := layer_annihilate U hl hr hlr
    rw [← he,plane] at hp
    have hx := congrArg (· * columns U.val hl) hp
    simpa only [screen,Matrix.mul_assoc,columns_iso (unit U),Matrix.mul_one,Matrix.zero_mul] using hx
  have hin : columns U.val hl = J * (Jᴴ * columns U.val hl) := by
    have hh := congrArg (· * columns U.val hl) hJ.complete
    rwa [Matrix.add_mul,he',add_zero,Matrix.one_mul,Matrix.mul_assoc,eq_comm] at hh
  have hs : columns ((hJ.insert G)*U).val hl = columns U.val hl := by
    change columns ((hJ.insert G).val * U.val) hl = _
    rw [columns_eq,Matrix.mul_assoc,← columns_eq,hin,← Matrix.mul_assoc,hJ.fixes]
  rw [screen,hs]
  rfl

lemma rotation (U : Group n) (j : Fin n) (hr : r ≤ n) (hj : j.val < r)
    (hW : Wᴴ * W = 1) (he : plane W = layer U j.isLt.le hr) :
    ∃ X : Group k → Fin k → ℂ, UnitaryLaw (haar k) X ∧
      ∀ G, ∃ V : Group n, screen U.val j.isLt.le = screen V.val j.isLt.le ∧
        W *ᵥ X G = V.val.col j := by
  have hk : k ≤ n := by
    have hg := Matrix.rank_mul_le_right Wᴴ W
    rw [hW,rank_one] at hg
    simpa using hg.trans (rank_le_card_height W)
  obtain ⟨J,hJ,ho⟩ := complement W (hW.symm ▸ Matrix.PosDef.one) (Nat.add_sub_of_le hk)
  have ho' := congrArg Matrix.conjTranspose ho
  rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_zero] at ho'
  have h : Complementary J W := ⟨hJ,hW,ho',Nat.sub_add_cancel hk⟩
  let x := Wᴴ *ᵥ U.val.col j
  have hx : W *ᵥ x = U.val.col j := by
    unfold x
    rw [mulVec_mulVec,show W*Wᴴ = _ from he,column_layer _ _ _ hj]
  have hn : ∑ i, ‖x i‖^2 = 1 := by
    rw [← isometry_norm hW x,hx]
    exact column_law U.val (unit U)
  refine ⟨_,vector x hn,fun G => ⟨h.insert G * U,(slide _ _ _ hj.le he h G).symm,?_⟩⟩
  change W *ᵥ G.val *ᵥ x = (h.insert G).val *ᵥ U.val.col j
  rw [mulVec_mulVec,← h.moves,← mulVec_mulVec,hx]

end Portion

end Kpz.Profile.UniformColour.Certificate.Square.Rotation
