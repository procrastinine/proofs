module

public import Mbl.Memory.Support

/-!
# Inserting a local operator into a larger product

A site embedding and local changes of basis labels identify a subsystem
of a finite quantum system. The map on operators tensors with the
identity on the remaining sites. In particular it preserves support
exactly as needed to test commutation with disjoint interactions.
-/

@[expose] public section

noncomputable section

namespace Mbl.Memory

open Matrix Ising
open scoped Matrix.Norms.L2Operator

namespace ProductSystem

variable {I J : Type*} {τ : I → Type*} {σ : J → Type*}

open scoped Classical

/-- The coordinates in a subsystem, allowing an arbitrary choice of
labels at each of its sites. -/
def readSites (e : I ↪ J) (u : ∀ i, τ i ≃ σ (e i)) (x : Config σ) : Config τ :=
  fun i => (u i).symm (x (e i))

/-- The configurations on the complementary sites. -/
abbrev Exterior (e : I ↪ J) (σ : J → Type*) :=
  (j : {j // j ∉ Set.range e}) → σ j

/-- Factor a configuration into the subsystem and its exterior. -/
def factorSites (e : I ↪ J) (u : ∀ i, τ i ≃ σ (e i)) :
    Config σ ≃ Config τ × Exterior e σ :=
  (Equiv.piEquivPiSubtypeProd (· ∈ Set.range e) σ).trans
    (Equiv.prodCongr ((Equiv.ofInjective e e.injective).piCongr
      (Z := fun j : Set.range e => σ j.val) (W := τ) u).symm (Equiv.refl _))

variable [Fintype I] [DecidableEq I] [∀ i, Fintype (τ i)]
    [Fintype J] [DecidableEq J] [∀ j, Fintype (σ j)] [∀ j, DecidableEq (σ j)]

/-- Tensor an operator with the identity outside the chosen subsystem. -/
def includeSites (e : I ↪ J) (u : ∀ i, τ i ≃ σ (e i)) : Op τ →⋆ₙₐ[ℂ] Op σ where
  toFun A := (blockDiagonal (fun _ : Exterior e σ => A)).submatrix
    (factorSites e u) (factorSites e u)
  map_smul' c A := by
    change (blockDiagonal (c • fun _ : Exterior e σ => A)).submatrix _ _ = _
    rw [Matrix.blockDiagonal_smul]
    rfl
  map_zero' := by
    change (blockDiagonal (0 : Exterior e σ → Op τ)).submatrix _ _ = _
    rw [Matrix.blockDiagonal_zero]
    rfl
  map_add' A B := by
    change (blockDiagonal ((fun _ : Exterior e σ => A) +
      (fun _ : Exterior e σ => B))).submatrix _ _ = _
    rw [Matrix.blockDiagonal_add]
    rfl
  map_mul' A B := by
    rw [Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal_mul]
  map_star' A := by
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_submatrix, Matrix.blockDiagonal_conjTranspose]

theorem includeSites_apply (e : I ↪ J) (u : ∀ i, τ i ≃ σ (e i)) (A : Op τ)
    (x y : Config σ) :
    includeSites e u A x y = if ∀ j ∉ Set.range e, x j = y j then
      A (readSites e u x) (readSites e u y) else 0 := by
  change blockDiagonal (fun _ : Exterior e σ => A) (factorSites e u x) (factorSites e u y) = _
  rw [Matrix.blockDiagonal_apply]
  have he : (factorSites e u x).2 = (factorSites e u y).2 ↔
      ∀ j ∉ Set.range e, x j = y j := by
    exact ⟨fun h j hj => congrFun h ⟨j, hj⟩, fun h => funext fun j => h j j.property⟩
  simp only [he]
  rfl

/-- Tensoring with the exterior identity sends any operator supported
on a set of sites to one supported on its image. -/
theorem OnSites.includeSites {S : Finset I} {A : Op τ} (h : OnSites S A)
    (e : I ↪ J) (u : ∀ i, τ i ≃ σ (e i)) :
    OnSites (S.image e) (ProductSystem.includeSites e u A) := by
  constructor
  · intro x y ha j hj
    rw [includeSites_apply] at ha
    split_ifs at ha with he
    · by_cases hs : j ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hs
        have hne : i ∉ S := fun hi => hj (Finset.mem_image_of_mem _ hi)
        exact (u i).symm.injective (h.support _ _ ha i hne)
      · exact he j hs
    · exact (ha rfl).elim
  · intro g hg x y
    let f : Relabel τ := fun i => ((u i).trans (g (e i))).trans (u i).symm
    have hf (i : I) (hi : i ∈ S) (v : τ i) : f i v = v := by
      change (u i).symm (g (e i) (u i v)) = v
      rw [hg _ (Finset.mem_image_of_mem _ hi), Equiv.symm_apply_apply]
    have hr (z : Config σ) :
        readSites e u (relabel g z) = relabel f (readSites e u z) := by
      funext i
      change (u i).symm (g (e i) (z (e i))) =
        (u i).symm (g (e i) (u i ((u i).symm (z (e i)))))
      rw [Equiv.apply_symm_apply]
    have he : (∀ j ∉ Set.range e, relabel g x j = relabel g y j) ↔
        ∀ j ∉ Set.range e, x j = y j :=
      ⟨fun ht j hj => (g j).injective (ht j hj), fun ht j hj => congrArg (g j) (ht j hj)⟩
    rw [includeSites_apply, includeSites_apply, hr x, hr y, h.fixed f hf]
    simp only [he]

end ProductSystem

end Mbl.Memory
