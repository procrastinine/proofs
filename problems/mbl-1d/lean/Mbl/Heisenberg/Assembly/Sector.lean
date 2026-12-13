module

public import Mbl.Heisenberg.Assembly.Conservation

/-!
# Restriction to a control string

Compression to the states with a fixed middle string is a contractive
linear map on all matrices, including analytic continuations. For a
matrix commuting with each middle spin, the compressions reconstruct
the matrix exactly.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Matrix Finset Mbl.Memory
open scoped Matrix.Norms.L2Operator

variable {Λ I M : Finset ℤ}

def bindControl (z : Config M) (s : Config I) : Config (I ∪ M) := fun i =>
  if hi : i.val ∈ I then s ⟨i.val,hi⟩ else z ⟨i.val,(mem_union.mp i.property).resolve_left hi⟩

lemma bind_active (z : Config M) (s : Config I) :
    restrictConfig (subset_union_left : I ⊆ I ∪ M) (bindControl z s) = s := by
  funext i
  simp [restrictConfig,bindControl,i.property]

lemma bind_middle (hd : Disjoint I M) (z : Config M) (s : Config I) :
    restrictConfig (subset_union_right : M ⊆ I ∪ M) (bindControl z s) = z := by
  funext i
  have hi : i.val ∉ I := disjoint_right.mp hd i.property
  simp [restrictConfig,bindControl,hi]

lemma bind_restrict (x : Config (I ∪ M)) :
    bindControl (restrictConfig (subset_union_right : M ⊆ I ∪ M) x)
      (restrictConfig (subset_union_left : I ⊆ I ∪ M) x) = x := by
  funext i
  unfold bindControl
  split <;> rfl

lemma bind_injective (I : Finset ℤ) (z : Config M) :
    Function.Injective (bindControl (I := I) z) :=
  Function.LeftInverse.injective (bind_active z)

lemma compression_norm {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    [DecidableEq α] [DecidableEq β] (f : β → α) (hf : Function.Injective f)
    (A : Matrix α α ℂ) : ‖A.submatrix f f‖ ≤ ‖A‖ := by
  let V : Matrix α β ℂ := (1 : Matrix α α ℂ).submatrix id f
  have hv : Vᴴ = (1 : Matrix α α ℂ).submatrix f id := by
    simp [V,conjTranspose_submatrix]
  have hvv : Vᴴ * V = 1 := by
    rw [hv]
    change (1 : Matrix α α ℂ).submatrix f (Equiv.refl α) * V = _
    rw [one_submatrix_mul]
    simp [V,submatrix_submatrix,submatrix_one f hf]
  have hvn : ‖V‖ = 1 := by
    have h := l2_opNorm_conjTranspose_mul_self V
    rw [hvv,norm_one] at h
    nlinarith [norm_nonneg V]
  have he : A.submatrix f f = Vᴴ * A * V := by
    rw [hv]
    change _ = (1 : Matrix α α ℂ).submatrix f (Equiv.refl α) * A *
      (1 : Matrix α α ℂ).submatrix (Equiv.refl α) f
    rw [one_submatrix_mul,mul_submatrix_one]
    simp
  rw [he]
  apply (l2_opNorm_mul _ _).trans
  rw [hvn,mul_one]
  apply (l2_opNorm_mul _ _).trans
  rw [l2_opNorm_conjTranspose,hvn,one_mul]

def sector (I : Finset ℤ) (z : Config M) : Op (I ∪ M) →L[ℂ] Op I :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun A => A.submatrix (bindControl z) (bindControl z)
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Op (I ∪ M) →ₗ[ℂ] Op I)

lemma sector_apply (z : Config M) (A : Op (I ∪ M)) (s t : Config I) :
    sector I z A s t = A (bindControl z s) (bindControl z t) := rfl

lemma sector_norm_le (z : Config M) (A : Op (I ∪ M)) : ‖sector I z A‖ ≤ ‖A‖ :=
  compression_norm _ (bind_injective I z) A

lemma sector_adjoint (z : Config M) {A : Op (I ∪ M)} (h : IsSelfAdjoint A) :
    IsSelfAdjoint (sector I z A) := by
  change IsSelfAdjoint (A.submatrix (bindControl z) (bindControl z))
  exact (h.isHermitian.submatrix _).isSelfAdjoint

lemma sector_controlled (hd : Disjoint I M) (U : Config M → Op I) (z : Config M) :
    sector I z (controlled hd (Subset.refl _) U) = U z := by
  ext s t
  rw [sector_apply,controlled_apply,bind_middle hd,bind_active,bind_active]
  apply ite_eq_left
  intro i hi
  simp only [bindControl,dite_eq_right hi]

lemma controlled_injective (hd : Disjoint I M) :
    Function.Injective (controlled hd (Subset.refl _)) := by
  intro U V h
  funext z
  rw [← sector_controlled hd U z,← sector_controlled hd V z,h]

lemma equal_outside_of_commute {A : Op Λ} {s t : Config Λ} (hne : A s t ≠ 0)
    (i : ↥Λ) (hc : Commute A (Z Λ i.val)) : s i = t i := by
  have he := congrArg (fun X : Op Λ => X s t) (commute_number_of_Z hc).eq
  change (A * number Λ i.val) s t = (number Λ i.val * A) s t at he
  simp only [Matrix.mul_apply,number_apply,mul_ite,ite_mul,zero_mul,mul_zero,
    Finset.sum_ite_eq,Finset.sum_ite_eq',mem_univ,↓reduceIte] at he
  cases hs : s i <;> cases ht : t i <;> simp_all

lemma controlled_sector (hd : Disjoint I M) (A : Op (I ∪ M))
    (hc : ∀ i ∈ M, Commute A (Z (I ∪ M) i)) :
    controlled hd (Subset.refl _) (fun z => sector I z A) = A := by
  ext s t
  rw [controlled_apply,sector_apply,bind_restrict]
  split
  next he =>
    have hm : restrictConfig (subset_union_right : M ⊆ I ∪ M) s =
        restrictConfig (subset_union_right : M ⊆ I ∪ M) t := by
      funext i
      exact he ⟨i.val,mem_union_right _ i.property⟩ (disjoint_right.mp hd i.property)
    rw [hm,bind_restrict]
  next he =>
    symm
    by_contra hne
    exact he fun i hi => equal_outside_of_commute hne i
      (hc i.val ((mem_union.mp i.property).resolve_left hi))

lemma sector_total (hd : Disjoint I M) (A : Op (I ∪ M))
    (hc : ∀ i ∈ M, Commute A (Z (I ∪ M) i)) (ha : Commute A (totalUp (I ∪ M)))
    (z : Config M) : Commute (sector I z A) (totalUp I) := by
  let U := fun z => sector I z A
  have he : controlled hd (Subset.refl _) U = A := controlled_sector hd A hc
  have ht : Commute A (embed subset_union_left (totalUp I)) :=
    (total_commute_iff subset_union_left fun i hi => by
      by_cases hm : i ∈ M
      · exact hc i hm
      · simp [Z,hi,hm]).mp ha
  have hu : Commute U (fun _ => totalUp I) := by
    apply controlled_injective hd
    rw [map_mul,map_mul,controlled_const,he]
    exact ht.eq
  exact congrFun hu.eq z

end Mbl.Heisenberg.Rotation
