module

public import Kpz.Profile.WaveSquareComplement

/-!
# Deleting one column of a rectangular overlap

When every other column is independent, the whole family is independent
as soon as a linear map that kills those other columns has a nonzero
value on the deleted column.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped ComplexOrder

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

variable {n k l d : ℕ}

def omitColumn (A : Matrix (Fin n) (Fin (k+1)) ℂ) (i : Fin (k+1)) :
    Matrix (Fin n) (Fin k) ℂ := A.submatrix id i.succAbove

variable {A : Matrix (Fin n) (Fin (k+1)) ℂ} {i : Fin (k+1)}

lemma omit_iso (h : Aᴴ * A = 1) (i : Fin (k+1)) :
    (omitColumn A i)ᴴ * omitColumn A i = 1 := by
  unfold omitColumn
  rw [conjTranspose_submatrix,← submatrix_mul _ _ _ _ _ Function.bijective_id,h]
  ext x y : 1
  simp [Matrix.one_apply]

lemma omit_ortho (h : Aᴴ * A = 1) (i : Fin (k+1)) :
    (omitColumn A i)ᴴ *ᵥ A.col i = 0 := by
  funext j
  change (Aᴴ * A) (i.succAbove j) i = (0:ℂ)
  rw [h,Matrix.one_apply_ne (Fin.succAbove_ne _ _)]

lemma omit_mul (T : Matrix (Fin l) (Fin n) ℂ) (A : Matrix (Fin n) (Fin (k+1)) ℂ)
    (i : Fin (k+1)) : omitColumn (T*A) i = T*omitColumn A i := rfl

lemma annihilate {T : Matrix (Fin l) (Fin n) ℂ}
    (h : T * omitColumn A i = 0) (j : Fin (k+1)) (hj : j ≠ i) (r : Fin l) :
    (T*A) r j = 0 := by
  obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq hj
  exact congrArg (fun M => M r t) h

lemma positive_more (hb : ((omitColumn A i)ᴴ * omitColumn A i).PosDef)
    {T : Matrix (Fin l) (Fin n) ℂ} (ho : T * omitColumn A i = 0)
    (hz : 0 < ∑ r, ‖(T*A) r i‖^2) : (Aᴴ * A).PosDef := by
  have ker : ∀ x, A *ᵥ x = 0 → x = 0 := by
    intro x hx
    have ht : (T * A) *ᵥ x = 0 := by rw [← mulVec_mulVec,hx,mulVec_zero]
    have hi : x i = 0 := by
      by_contra hxi
      have he (r : Fin l) : (T*A) r i = 0 := by
        apply (mul_eq_zero.mp (show (T*A) r i * x i = 0 from ?_)).resolve_right hxi
        have hr := congrFun ht r
        rw [mulVec,dotProduct,Finset.sum_eq_single i] at hr
        · exact hr
        · intro j _ hj
          rw [annihilate ho _ hj,zero_mul]
        · simp
      simp [he] at hz
    have he : omitColumn A i *ᵥ (x ∘ i.succAbove) = 0 := by
      funext r
      have hr := congrFun hx r
      simp only [mulVec,dotProduct,Fin.sum_univ_succAbove _ i,hi,mul_zero,zero_add] at hr
      exact hr
    have hy : x ∘ i.succAbove = 0 := by
      apply hb.mulVec_injective
      rw [← mulVec_mulVec,he,mulVec_zero,mulVec_zero]
    funext j
    by_cases hj : j=i
    · rwa [hj,Pi.zero_apply]
    obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq hj
    exact congrFun hy t
  apply Matrix.PosDef.conjTranspose_mul_self
  intro x y hxy
  exact sub_eq_zero.mp (ker _ (by rw [mulVec_sub,hxy,sub_self]))

end Kpz.Profile.UniformColour.Certificate.Square.Rotation
