module

public import Kpz.Profile.WaveSquareInsert
public import Kpz.Profile.WaveSquareGram

/-!
# Conditional distribution of a column distance

Fix the other columns and the full rotation. Randomise the remaining
direction in the orthogonal complement. The residual after projection on
the first plane is its projection on the part of that plane perpendicular
to the fixed columns. Its squared length therefore has a beta law.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

variable {d n k l : ℕ}
  {V : Matrix (Fin d) (Fin (k+1)) ℂ} {F : Matrix (Fin d) (Fin l) ℂ}
  {i : Fin (k+1)} {S : Matrix (Fin n) (Fin d) ℂ}

private lemma new_column (hV : Vᴴ*V=1) (h : Complementary (omitColumn V i) F)
    (U : Matrix (Fin n) (Fin (n-k)) ℂ) (J : Group l) :
    (Uᴴ * (S * (h.insert J).val * V)).col i =
      (Fᴴ * (Sᴴ * U))ᴴ *ᵥ (J.val *ᵥ Fᴴ *ᵥ V.col i) := by
  have hm : (h.insert J).val *ᵥ V.col i = F *ᵥ J.val *ᵥ Fᴴ *ᵥ V.col i := by
    rw [mulVec_mulVec _ F J.val,← h.moves,← mulVec_mulVec,h.coordinates (omit_ortho hV i)]
  simp only [col_mul_eq_mulVec_col,← mulVec_mulVec,hm,conjTranspose_mul,
    conjTranspose_conjTranspose]

lemma residual (hV : Vᴴ*V=1) (h : Complementary (omitColumn V i) F)
    (hS : S * Sᴴ=1) (hb : ((S*omitColumn V i)ᴴ * (S*omitColumn V i)).PosDef)
    (hk : k < n) :
    BetaLaw (haar l) (fun J => gramValue (S * (h.insert J).val * V) i) (n-k) l := by
  obtain ⟨U,hu,ho⟩ := complement (S*omitColumn V i) hb
    (show k+(n-k)=n by omega)
  have ht : (Sᴴ*U)ᴴ * (Sᴴ*U) = 1 := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc S Sᴴ,hS,Matrix.one_mul,hu]
  have ha : (omitColumn V i)ᴴ * (Sᴴ*U) = 0 := by
    rw [← conjTranspose_eq_zero,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,conjTranspose_conjTranspose,Matrix.mul_assoc,ho]
  have hf : ∑ t, ‖(Fᴴ *ᵥ V.col i) t‖^2 = 1 := by
    rw [← isometry_norm h.extra,h.coordinates (omit_ortho hV i),column_law V hV]
  have hβ := BetaLaw.of_isometry (vector (Fᴴ *ᵥ V.col i) hf)
    (Fᴴ * (Sᴴ*U)) (h.plane ht ha) (Nat.sub_pos_of_lt hk)
  refine hβ.congr (gram_measurable ?_ _) ?_
  · have hc : Continuous (fun J => (h.insert J).val) := continuous_subtype_val.comp h.continuous
    exact (continuous_const.matrix_mul hc).matrix_mul continuous_const
  filter_upwards [hβ.positive_ae] with J hz
  let D := S*(h.insert J).val*V
  have he : omitColumn D i = S * omitColumn V i := by
    unfold D
    rw [omit_mul,Matrix.mul_assoc,h.fixes]
  have he' : Uᴴ*omitColumn D i=0 := by rwa [he]
  have hz' : 0 < ∑ r, ‖(Uᴴ*D) r i‖^2 := by
    rw [← new_column hV h U J] at hz
    exact hz
  have hd : (Dᴴ*D).PosDef := positive_more (by rw [he]; exact hb) he' hz'
  rw [← new_column hV h U J]
  exact (Angular.inverse_gram_projection hd i U hu (annihilate he') (by omega)).symm

end Kpz.Profile.UniformColour.Certificate.Square.Rotation
