import Kpz.Profile.ScatterHighestSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Orthogonal projections in matrix coordinates

Realize the orthogonal projection onto a subspace of column vectors as
a matrix. An invariant subspace for an adjoint-closed family has a
projection commuting with each member of the family.
-/

noncomputable section

open Matrix Kpz.Lax Finset
open scoped ComplexOrder

namespace Kpz.Profile.Scatter

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Columns

variable (W : Submodule ℂ (ι → ℂ))

def subspace := W.comap (WithLp.linearEquiv 2 ℂ (ι → ℂ)).toLinearMap

def project : Matrix ι ι ℂ :=
  let e := WithLp.linearEquiv 2 ℂ (ι → ℂ)
  LinearMap.toMatrix' (e.toLinearMap.comp
    ((subspace W).starProjection.toLinearMap.comp e.symm.toLinearMap))

lemma apply (v : ι → ℂ) :
    project W *ᵥ v = ((subspace W).starProjection (WithLp.toLp 2 v)).ofLp := by
  rw [← Matrix.toLin'_apply,project,Matrix.toLin'_toMatrix']
  rfl

lemma mem (v : ι → ℂ) : project W *ᵥ v ∈ W := by
  rw [apply]
  exact (subspace W).starProjection_apply_mem _

lemma fixes (v : ι → ℂ) : project W *ᵥ v = v ↔ v ∈ W := by
  rw [apply]
  change ((subspace W).starProjection (WithLp.toLp 2 v)).ofLp =
      (WithLp.toLp 2 v).ofLp ↔ WithLp.toLp 2 v ∈ subspace W
  rw [← Submodule.starProjection_eq_self_iff]
  exact (WithLp.linearEquiv 2 ℂ (ι → ℂ)).injective.eq_iff

lemma orth (v : ι → ℂ) {u : ι → ℂ} (hu : u ∈ W) :
    star (v - project W *ᵥ v) ⬝ᵥ u = 0 := by
  have h := Submodule.starProjection_inner_eq_zero (K:=subspace W) (WithLp.toLp 2 v)
    (WithLp.toLp 2 u) hu
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm] at h
  rw [apply]
  exact h

lemma eq_of_mem {v u : ι → ℂ} (hu : u ∈ W)
    (h : ∀ w ∈ W, star (v - u) ⬝ᵥ w = 0) : u = project W *ᵥ v := by
  rw [apply]
  symm
  refine congrArg WithLp.ofLp (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (K:=subspace W) (u:=WithLp.toLp 2 v) (v:=WithLp.toLp 2 u) hu ?_)
  intro w hw
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  exact h _ hw

lemma zero {v : ι → ℂ} (h : ∀ w ∈ W, star v ⬝ᵥ w = 0) : project W *ᵥ v = 0 :=
  (eq_of_mem W W.zero_mem (by simpa using h)).symm

lemma idem : project W * project W = project W := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec]
  exact (fixes W _).mpr (mem W _)

lemma herm : (project W)ᴴ = project W := by
  have h (v w : ι → ℂ) :
      star (project W *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ project W *ᵥ w := by
    have h₁ := orth W v (mem W w)
    have h₂ := congrArg star (orth W w (mem W v))
    rw [star_sub,sub_dotProduct,sub_eq_zero] at h₁
    rw [star_dotProduct,star_star,star_zero,dotProduct_sub,sub_eq_zero] at h₂
    exact h₂.trans h₁.symm
  ext i j
  have h' := h (Pi.single i 1) (Pi.single j 1)
  simpa [mulVec,dotProduct,Pi.single_apply] using h'

lemma comm {A : Matrix ι ι ℂ} (ha : ∀ v ∈ W, A *ᵥ v ∈ W)
    (hb : ∀ v ∈ W, Aᴴ *ᵥ v ∈ W) : Commute (project W) A := by
  change project W * A = A * project W
  symm
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine eq_of_mem _ (ha _ (mem W _)) ?_
  intro w hw
  rw [← mulVec_sub,dot_mulVec_conj]
  exact orth W _ (hb w hw)

end Columns
end Kpz.Profile.Scatter
