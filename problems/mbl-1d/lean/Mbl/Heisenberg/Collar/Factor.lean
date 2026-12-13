module

public import Mbl.Heisenberg.Collar.Split
public import Mbl.Heisenberg.Collar.Tensor

/-!
# Factorization of the normalized eigenvectors

At a missing bond the product rotation is unitary and diagonalizes
the chain. Its diagonal is real and at least one half, so the phases
and the ordering agree with those of the full rotation. As a result
the diagonal correction is additive and a boundary exchange depends
only on the component touching that boundary.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Collar

open Matrix Finset Mbl.Memory Spectral Rotation Rotation.CoreProblem
open scoped Matrix.Norms.L2Operator

variable {p : Base} {Λ Γ L R : Finset ℤ} {i j : ℤ} {x : Point}

namespace Split

variable (s : Split Λ L R i) (h : Valid p Λ) (hx : Allowed p.u x)
    (hr : RealPoint x) (hz : x.bond i = 0)
include s h hx hr hz

lemma transform :
    coords (embed s.left (p.forward L x) * embed s.right (p.forward R x)) (p.model Λ x) =
      embed s.left (coords (p.forward L x) (p.model L x)) +
      embed s.right (coords (p.forward R x) (p.model R x)) := by
  rw [s.model p hz]
  exact coords_disjoint _ _ s.disjoint ((h.subset s.left).forward_unitary hx hr)
    ((h.subset s.right).forward_unitary hx hr) _ _

lemma factor :
    p.forward Λ x = embed s.left (p.forward L x) * embed s.right (p.forward R x) := by
  have hl := h.subset s.left
  have hr' := h.subset s.right
  refine unique_columns (h.small hx) h.gaps
    ((unitary (Op Λ)).mul_mem (unitary_embed s.left (hl.forward_unitary hx hr))
      (unitary_embed s.right (hr'.forward_unitary hx hr))) ?_
    (product_positive s.left s.right s.disjoint (hl.positive hx hr) (hr'.positive hx hr))
  obtain ⟨e,he⟩ := hl.diagonal hx hr
  obtain ⟨f,hf⟩ := hr'.diagonal hx hr
  refine ⟨fun z => e (restrictConfig s.left z) + f (restrictConfig s.right z),?_⟩
  change coords _ (p.model Λ x) = _
  rw [s.transform h hx hr hz,he,hf]
  simp only [realDiag,embed_diagonal,Matrix.diagonal_add,Complex.ofReal_add]

lemma correction :
    p.correction Λ x = embed s.left (p.correction L x) + embed s.right (p.correction R x) := by
  rw [h.correction_eq hx hr,s.factor h hx hr hz,s.transform h hx hr hz,s.bare,
    (h.subset s.left).correction_eq hx hr,(h.subset s.right).correction_eq hx hr,
    map_sub,map_sub]
  abel

lemma correction_embed (k : Λ ⊆ Γ) :
    embed k (p.correction Λ x) =
      embed (s.left.trans k) (p.correction L x) + embed (s.right.trans k) (p.correction R x) := by
  rw [s.correction h hx hr hz,map_add,embed_trans,embed_trans]

lemma boundary_left (k : Λ ⊆ Γ) (hj : Disjoint R {j,j+1}) :
    p.boundary k j x = p.boundary (s.left.trans k) j x := by
  rw [h.boundary_eq hx hr,(h.subset s.left).boundary_eq hx hr,s.factor h hx hr hz,
    map_mul,embed_trans,embed_trans]
  exact coords_cancel_right (unitary_embed _ ((h.subset s.right).forward_unitary hx hr))
    (((embed_supported _ _).commute (exchange_supported Γ j) hj).smul_right _)
    (embedded_commute _ _ s.disjoint _ _)

lemma boundary_right (k : Λ ⊆ Γ) (hj : Disjoint L {j,j+1}) :
    p.boundary k j x = p.boundary (s.right.trans k) j x := by
  rw [h.boundary_eq hx hr,(h.subset s.right).boundary_eq hx hr,s.factor h hx hr hz,
    map_mul,embed_trans,embed_trans]
  exact coords_cancel_left (unitary_embed _ ((h.subset s.left).forward_unitary hx hr))
    (((embed_supported _ _).commute (exchange_supported Γ j) hj).smul_right _) _

end Split

end Mbl.Heisenberg.Collar
