import Kpz.ThermalCurrent.VertexRootBlocks

/-!
# Joint eigenspaces of commuting Hermitian matrices

On each irreducible summand of a commuting family, every member
of the family acts by a real scalar. We use the same projections
for the adjoint action and for a spin in a field.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.ThermalCurrent.Reduction

variable {D I : Type} [Fintype D] [DecidableEq D] {T : I → Mat D} {P : Mat D}

omit [DecidableEq D] in
lemma Block.eigen (h : Block T P) (ht : ∀ i, (T i)ᴴ = T i)
    (hc : ∀ i j, Commute (T i) (T j)) (a : I) :
    ∃ z : ℝ, T a * P = (z:ℂ) • P := by
  obtain ⟨z,hz⟩ := h.scalar (T a * P)
    (by rw [← Matrix.mul_assoc,(h.inv a).eq,Matrix.mul_assoc,h.idem])
    (by rw [Matrix.mul_assoc,h.idem])
    (fun b => (hc a b).mul_left (h.inv b))
  have he := congrArg Matrix.conjTranspose hz
  rw [conjTranspose_mul,h.herm,ht,(h.inv a).eq,hz,conjTranspose_smul,h.herm] at he
  have hh := smul_left_injective ℂ h.nonzero he
  refine ⟨z.re,hz.trans ?_⟩
  rw [Complex.re_eq_add_conj,← Complex.star_def,← hh]
  congr 1
  ring

/-- The projections in a joint spectral decomposition, together with
the labels of all commuting matrices on each summand. -/
structure Resolution (T : I → Mat D) (J : Type) [Fintype J] where
  P : J → Mat D
  block : ∀ j, Block T (P j)
  orth : ∀ i j, i ≠ j → P i * P j = 0
  total : ∑ j, P j = 1
  value : J → I → ℝ
  eigen : ∀ j i, T i * P j = (value j i:ℂ) • P j

theorem resolve (T : I → Mat D) (ht : ∀ i, (T i)ᴴ = T i)
    (hc : ∀ i j, Commute (T i) (T j)) :
    ∃ (J : Type) (_ : Fintype J), Nonempty (Resolution T J) := by
  obtain ⟨J,_,P,hp,ho,hs⟩ := decompose T ht
  choose w hw using fun j => (hp j).eigen ht hc
  exact ⟨J,inferInstance,⟨P,hp,ho,hs,w,hw⟩⟩

end Kpz.ThermalCurrent.Reduction
