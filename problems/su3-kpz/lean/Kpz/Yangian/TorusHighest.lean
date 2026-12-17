import Kpz.Yangian.TorusConnected
import Kpz.Yangian.TorusStrings

/-!
# The highest root is long and induces a three-level grading

Choose a longest positive root, breaking ties by the chamber functional.
A raising step would reflect it to a longest root farther up the chamber.
Thus it is highest. The root string in the opposite highest direction
has at most one step for every other positive root.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.RootConstruction

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

namespace Torus

variable {C : Torus V r} {w v : Fin r → ℝ} {X Y : One d}
namespace Chamber
variable {D : C.Chamber} {i j : D.Positive}
namespace Seeds

variable {B : Seeds D} {θ : D.Positive}

lemma longest_is_highest (B : Seeds D) (β : D.Positive)
    (hm : ∀ i : D.Positive, i.val ⬝ᵥ i.val ≤ β.val ⬝ᵥ β.val)
    (ht : ∀ i : D.Positive, i.val ⬝ᵥ i.val = β.val ⬝ᵥ β.val →
      D.u ⬝ᵥ i.val ≤ D.u ⬝ᵥ β.val) : B.Highest β := by
  intro i
  by_contra hn
  have hmax {w : Fin r → ℝ} (hw : C.HasWeight w) : w ⬝ᵥ w ≤ β.val ⬝ᵥ β.val := by
    by_cases hz : w = 0
    · rw [hz,zero_dotProduct]; exact (square_pos (D.nonzero β)).le
    rcases D.signs hw hz with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact hm j
    rw [neg_dotProduct,dotProduct_neg,neg_neg]
    exact hm j
  have hl : adM (B.E i)ᴴ (B.E β) = 0 := by
    by_contra hh
    have hp := hmax ⟨_,(B.unit i).toEigen.bracket (B.unit β).toEigen,hn⟩
    have hm := hmax ⟨_,(B.unit i).toEigen.adj.bracket (B.unit β).toEigen,hh⟩
    simp only [add_dotProduct,dotProduct_add,neg_dotProduct,dotProduct_neg] at hp hm
    linarith [square_pos (D.nonzero i)]
  obtain ⟨k,hk,he,hp⟩ := endpoint (B.unit i) (B.unit β).toEigen D.cpos (D.nonzero i)
    ((B.unit β).ne_zero D.cpos.ne') hl
  have hf : D.u ⬝ᵥ β.val < D.u ⬝ᵥ (β.val+(k:ℝ) • i.val) := by
    rw [dotProduct_add,dotProduct_smul,smul_eq_mul]
    exact lt_add_of_pos_right _ (mul_pos (by exact_mod_cast hp hn) i.prop.2)
  exact hf.not_ge (ht ⟨_,hk,β.prop.2.trans hf⟩ (reflected_norm he))

lemma Highest.longest (h : B.Highest θ) (i : D.Positive) :
    i.val ⬝ᵥ i.val ≤ θ.val ⬝ᵥ θ.val := by
  classical
  obtain ⟨j,_,hm⟩ := Finset.exists_max_image Finset.univ
    (fun j : D.Positive => j.val ⬝ᵥ j.val) ⟨θ,mem_univ _⟩
  let A := Finset.univ.filter (fun k : D.Positive => k.val ⬝ᵥ k.val = j.val ⬝ᵥ j.val)
  obtain ⟨β,hβ,ht⟩ := Finset.exists_max_image A (fun i => D.u ⬝ᵥ i.val)
    ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have he := (mem_filter.mp hβ).2
  have hm' : ∀ k : D.Positive, k.val ⬝ᵥ k.val ≤ β.val ⬝ᵥ β.val :=
    fun k => (hm k (mem_univ _)).trans_eq he.symm
  have hβ' := longest_is_highest B β hm'
    (fun k hk => ht k (mem_filter.mpr ⟨mem_univ _,hk.trans he⟩))
  have ht' : β = θ := by
    by_contra hn
    exact (h.priority β hn).not_ge (hβ'.priority θ (Ne.symm hn)).le
  rw [← ht']
  exact hm' i

lemma Highest.lower_bound (h : B.Highest θ) {w : Fin r → ℝ} (hw : C.HasWeight w) :
    -(D.u ⬝ᵥ θ.val) ≤ D.u ⬝ᵥ w := by
  by_cases hz : w = 0
  · rw [hz,dotProduct_zero]; exact neg_nonpos.mpr θ.prop.2.le
  rcases D.signs hw hz with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact (neg_nonpos.mpr θ.prop.2.le).trans i.prop.2.le
  rw [dotProduct_neg,neg_le_neg_iff]
  by_cases e : i = θ
  · exact e ▸ le_rfl
  exact (h.priority i e).le

lemma Highest.grade (h : B.Highest θ) (i : D.Positive) (hi : i ≠ θ) :
    θ.val ⬝ᵥ i.val = 0 ∨ θ.val ⬝ᵥ i.val = (θ.val ⬝ᵥ θ.val) / 2 := by
  have hl : adM ((B.E θ)ᴴ)ᴴ (B.E i) = 0 := by
    rw [conjTranspose_conjTranspose,ad_skew,h i,neg_zero]
  obtain ⟨k,hk,he,_⟩ := endpoint (B.unit θ).adj (B.unit i).toEigen D.cpos
    (neg_ne_zero.mpr (D.nonzero θ)) ((B.unit i).ne_zero D.cpos.ne') hl
  have hb := h.lower_bound hk
  rw [dotProduct_add,dotProduct_smul,dotProduct_neg,smul_eq_mul] at hb
  have hle : k < 2 := by
    by_contra! hh
    have h' : (2:ℝ) ≤ k := by exact_mod_cast hh
    linarith [mul_le_mul_of_nonneg_right h' θ.prop.2.le,h.priority i hi]
  rw [neg_dotProduct,neg_dotProduct,dotProduct_neg,neg_neg] at he
  interval_cases k
  · left; norm_num at he; exact he
  right
  norm_num at he
  linarith

end Seeds

end Chamber

end Torus
end Kpz.Yangian.RootConstruction

