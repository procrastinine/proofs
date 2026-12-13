module

public import Mbl.Heisenberg.Preparation.Cut
public import Mbl.Heisenberg.Current

/-!
# Operators selected by classical control spins

For disjoint sets I and M, a configuration on M chooses one operator
on I. In the full spin space these choices act on orthogonal sectors.
The resulting representation is a unital star algebra homomorphism
and is contractive for the maximum of the sector norms.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Matrix Finset Mbl.Memory
open scoped Matrix.Norms.L2Operator

variable {Λ Γ I M N J : Finset ℤ} {i : ℤ}

/-- Projector onto a specified control string in a larger volume. -/
def selector (h : M ⊆ Λ) (z : Config M) : Op Λ :=
  diagonal fun s => if restrictConfig h s = z then 1 else 0

lemma selector_supported (h : M ⊆ Λ) (z : Config M) : Supported M (selector h z) := by
  have hp := embed_supported h (diagonal fun s => if s = z then (1:ℂ) else 0)
  rwa [embed_diagonal] at hp

lemma diagonal_commute (f g : Config Λ → ℂ) : Commute (diagonal f) (diagonal g) := by
  rw [Commute,SemiconjBy,diagonal_mul_diagonal,diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun x => mul_comm _ _)

lemma selector_star (h : M ⊆ Λ) (z : Config M) : star (selector h z) = selector h z := by
  ext x y
  by_cases he : x = y
  · subst y
    simp [selector]
  · simp [selector,he,Ne.symm he]

lemma selector_mul (h : M ⊆ Λ) (z z' : Config M) :
    selector h z * selector h z' = if z = z' then selector h z else 0 := by
  rw [selector,selector,diagonal_mul_diagonal]
  split
  next he =>
    subst z'
    congr 1
    funext s
    split <;> simp
  next he =>
    rw [← diagonal_zero]
    congr 1
    funext s
    split_ifs <;> simp_all

lemma selectors_sum (h : M ⊆ Λ) : ∑ z : Config M, selector h z = 1 := by
  ext s t
  rw [Matrix.sum_apply]
  by_cases hs : s = t
  · subst t
    simp [selector]
  · simp [selector,hs]

lemma selector_commute_embed (hm : M ⊆ Λ) (hi : I ⊆ Λ) (hd : Disjoint I M)
    (z : Config M) (X : Op I) : Commute (selector hm z) (embed hi X) :=
  (selector_supported hm z).commute (embed_supported hi X) hd.symm

def controlSum (h : I ∪ M ⊆ Λ) (U : Config M → Op I) : Op Λ :=
  ∑ z, selector (subset_union_right.trans h) z * embed (subset_union_left.trans h) (U z)

lemma controlSum_const (h : I ∪ M ⊆ Λ) (X : Op I) :
    controlSum h (fun _ => X) = embed (subset_union_left.trans h) X := by
  rw [controlSum,← Finset.sum_mul,selectors_sum,one_mul]

lemma controlSum_mul (hd : Disjoint I M) (h : I ∪ M ⊆ Λ) (U V : Config M → Op I) :
    controlSum h (U*V) = controlSum h U * controlSum h V := by
  simp only [controlSum,Finset.sum_mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single z]
  · rw [(selector_commute_embed _ _ hd z (U z)).symm.mul_mul_mul_comm,
      selector_mul,ite_eq_left rfl,Pi.mul_apply,map_mul]
  · intro z' _ hne
    rw [(selector_commute_embed _ _ hd z' (U z)).symm.mul_mul_mul_comm,
      selector_mul,ite_eq_right hne.symm,zero_mul]
  · simp

lemma controlSum_star (hd : Disjoint I M) (h : I ∪ M ⊆ Λ) (U : Config M → Op I) :
    controlSum h (star U) = star (controlSum h U) := by
  rw [controlSum,controlSum,star_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [star_mul,selector_star,Pi.star_apply,← map_star]
  exact (selector_commute_embed _ _ hd z _).eq

/-- The orthogonal sum over the control sectors, extended by the identity
on unused sites. -/
def controlled (hd : Disjoint I M) (h : I ∪ M ⊆ Λ) : (Config M → Op I) →⋆ₐ[ℂ] Op Λ where
  toFun := controlSum h
  map_mul' := controlSum_mul hd h
  map_one' := (controlSum_const h 1).trans (map_one _)
  map_zero' := (controlSum_const h 0).trans (map_zero _)
  map_add' U V := by simp [controlSum,mul_add,sum_add_distrib]
  map_star' := controlSum_star hd h
  commutes' c := (controlSum_const h (algebraMap ℂ (Op I) c)).trans (AlgHomClass.commutes _ _)

lemma controlled_const (hd : Disjoint I M) (h : I ∪ M ⊆ Λ) (X : Op I) :
    controlled hd h (fun _ => X) = embed (subset_union_left.trans h) X :=
  controlSum_const h X

lemma controlled_apply (hd : Disjoint I M) (h : I ∪ M ⊆ Λ) (U : Config M → Op I)
    (s t : Config Λ) :
    controlled hd h U s t =
      if ∀ j : ↥Λ, j.val ∉ I → s j = t j then
        U (restrictConfig (subset_union_right.trans h) s)
          (restrictConfig (subset_union_left.trans h) s)
          (restrictConfig (subset_union_left.trans h) t) else 0 := by
  change controlSum h U s t = _
  simp only [controlSum,Matrix.sum_apply,selector,diagonal_mul,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq,mem_univ,↓reduceIte,embed_apply]

lemma controlled_supported (hd : Disjoint I M) (h : I ∪ M ⊆ Λ) (U : Config M → Op I) :
    Supported (I ∪ M) (controlled hd h U) :=
  Supported.sum _ fun z _ => ((selector_supported _ z).mono subset_union_right).mul
    ((embed_supported _ _).mono subset_union_left)

lemma controlled_norm_le (hd : Disjoint I M) (h : I ∪ M ⊆ Λ)
    (U : Config M → Op I) {r : ℝ} (hr : 0 ≤ r) (hu : ∀ z, ‖U z‖ ≤ r) :
    ‖controlled hd h U‖ ≤ r :=
  (NonUnitalStarAlgHom.norm_apply_le (controlled hd h) U).trans
    ((pi_norm_le_iff_of_nonneg hr).mpr hu)

lemma continuous_controlled (hd : Disjoint I M) (h : I ∪ M ⊆ Λ) :
    Continuous (controlled hd h) :=
  (controlled hd h).toAlgHom.toLinearMap.continuous_of_finiteDimensional

lemma controlled_unitary (hd : Disjoint I M) (h : I ∪ M ⊆ Λ)
    (U : Config M → Op I) (hu : ∀ z, U z ∈ unitary (Op I)) :
    controlled hd h U ∈ unitary (Op Λ) := by
  have h₁ : star U * U = 1 := funext fun z => (hu z).1
  have h₂ : U * star U = 1 := funext fun z => (hu z).2
  constructor <;> rw [← map_star,← map_mul] <;> simp [h₁,h₂]

lemma embed_controlled (hd : Disjoint I M) (h : I ∪ M ⊆ Λ) (h' : Λ ⊆ Γ)
    (U : Config M → Op I) : embed h' (controlled hd h U) = controlled hd (h.trans h') U := by
  change embed h' (controlSum h U) = controlSum (h.trans h') U
  simp only [controlSum,map_sum,map_mul,selector,embed_diagonal,restrictConfig_trans,embed_trans]
  rfl

lemma controlled_commute (hd : Disjoint I M) (h : I ∪ M ⊆ Λ) (hd' : Disjoint J N)
    (h' : J ∪ N ⊆ Λ) (U : Config M → Op I) (V : Config N → Op J)
    (hi : Disjoint I (J ∪ N)) (hj : Disjoint J (I ∪ M)) :
    Commute (controlled hd h U) (controlled hd' h' V) := by
  change Commute (controlSum h U) (controlSum h' V)
  apply Commute.sum_left
  intro z _
  apply Commute.sum_right
  intro w _
  exact ((diagonal_commute _ _).mul_right
    (selector_commute_embed _ _ (hj.mono_right subset_union_right) z (V w))).mul_left
      (((selector_commute_embed _ _ (hi.mono_right subset_union_right) w (U z)).symm).mul_right
        ((embed_supported _ (U z)).commute (embed_supported _ (V w))
          (hi.mono_right subset_union_left)))

lemma selector_Z (h : M ⊆ Λ) (z : Config M) (i : ℤ) :
    Commute (selector h z) (Z Λ i) := by
  unfold Z
  split
  · exact diagonal_commute _ _
  · exact Commute.zero_right _

lemma controlled_Z (hd : Disjoint I M) (h : I ∪ M ⊆ Λ) (U : Config M → Op I) (hi : i ∉ I) :
    Commute (controlled hd h U) (Z Λ i) := by
  change Commute (controlSum h U) _
  apply Commute.sum_left
  intro z _
  exact (selector_Z _ _ _).mul_left ((embed_supported _ _).commute (Z_supported _ _)
    (disjoint_singleton_right.mpr hi))

end Mbl.Heisenberg.Rotation
