import Kpz.Yangian.TraceProjection
import Kpz.Yangian.Triangle

/-!
# Invariant right ideals and orthogonal projections

A right ideal of matrices is determined by its column space. The
matrices in it whose adjoints are also in it form a self-adjoint
corner. Projecting the identity onto this corner gives the support
projection, which commutes with every Hermitian generator preserving
the right ideal.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


namespace Reduction

open scoped ComplexOrder

variable {D I : Type} [Fintype D] [DecidableEq D]
    {T : I → Mat D} {M : Submodule ℂ (Mat D)} {P : Mat D}

structure Stable (T : I → Mat D) (M : Submodule ℂ (Mat D)) : Prop where
  left : ∀ i, ∀ X ∈ M, T i * X ∈ M
  right : ∀ Y, ∀ X ∈ M, X * Y ∈ M

/-- Irreducibility expressed by the scalar commutant in a corner. -/
def Scalar (T : I → Mat D) (P : Mat D) : Prop :=
  ∀ X, P * X = X → X * P = X → (∀ i, Commute X (T i)) → ∃ z : ℂ, X = z • P

structure Block (T : I → Mat D) (P : Mat D) : Prop where
  nonzero : P ≠ 0
  herm : Pᴴ = P
  idem : P * P = P
  inv : ∀ i, Commute P (T i)
  scalar : Scalar T P

omit [DecidableEq D] in
private def corner (M : Submodule ℂ (Mat D)) : Submodule ℂ (Mat D) where
  carrier := {X | X ∈ M ∧ Xᴴ ∈ M}
  zero_mem' := by simp
  add_mem' := by
    rintro X Y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨M.add_mem hx hy, by rw [conjTranspose_add]; exact M.add_mem hx' hy'⟩
  smul_mem' := by
    rintro z X ⟨hx,hx'⟩
    exact ⟨M.smul_mem z hx, by rw [conjTranspose_smul]; exact M.smul_mem _ hx'⟩

omit [Fintype D] [DecidableEq D] in
private lemma corner_star (M : Submodule ℂ (Mat D)) : SelfAdjointSpace (corner M) :=
  fun _ h => ⟨h.2,by rw [conjTranspose_conjTranspose]; exact h.1⟩

theorem Stable.project (h : Stable T M) (ht : ∀ i, (T i)ᴴ = T i) :
    ∃ P ∈ M, Pᴴ = P ∧ P * P = P ∧ (∀ i, Commute P (T i)) ∧
      ∀ X ∈ M, P * X = X := by
  have hs := corner_star M
  obtain ⟨π,hπ⟩ := hs.projection
  let P := π 1
  have hp : P ∈ corner M := hπ.mem _
  have hf (A : Mat D) (ha : A ∈ corner M) : P * A = A := by
    have hl : ∀ X ∈ corner M, A * X ∈ corner M := by
      intro X hx
      exact ⟨h.right X A ha.1,by rw [conjTranspose_mul]; exact h.right _ _ hx.2⟩
    have hr : ∀ X ∈ corner M, X * A ∈ corner M := by
      intro X hx
      exact ⟨h.right A X hx.1,by rw [conjTranspose_mul]; exact h.right _ _ ha.2⟩
    rw [show P = π 1 from rfl,← hπ.right hs hl hr,one_mul,hπ.fix hs ha]
  refine ⟨P,hp.1,?_,hf _ hp,?_,?_⟩
  · have he := hf _ (hs _ hp)
    have hd := congrArg Matrix.conjTranspose he
    rwa [conjTranspose_mul,conjTranspose_conjTranspose,he] at hd
  · intro i
    have hl : ∀ X ∈ corner M, T i * X ∈ corner M := by
      intro X hx
      exact ⟨h.left i X hx.1,by rw [conjTranspose_mul,ht]; exact h.right _ _ hx.2⟩
    have hr : ∀ X ∈ corner M, X * T i ∈ corner M := by
      intro X hx
      exact ⟨h.right _ X hx.1,by rw [conjTranspose_mul,ht]; exact h.left _ _ hx.2⟩
    show π 1 * T i = T i * π 1
    rw [← hπ.right hs hl hr,← hπ.left hs hl hr,one_mul,mul_one]
  intro X hx
  have hq : X * Xᴴ ∈ M := h.right _ _ hx
  have he := hf (X * Xᴴ) ⟨hq,by rw [conjTranspose_mul,conjTranspose_conjTranspose]; exact hq⟩
  have hg : (P * X - X) * Xᴴ = 0 := by
    rw [sub_mul,mul_assoc,he,sub_self]
  apply sub_eq_zero.mp
  apply Matrix.self_mul_conjTranspose_eq_zero.mp
  rw [conjTranspose_sub,conjTranspose_mul,mul_sub,← mul_assoc,hg,zero_mul,sub_zero]

theorem Block.range (b : Block T P) (h : Stable T M) (ht : ∀ i, (T i)ᴴ = T i)
    (hs : ∀ X ∈ M, P * X = X) {Y : Mat D} (hy : Y ∈ M) (hne : Y ≠ 0) :
    P ∈ M := by
  obtain ⟨Q,hq,hg,_,hi,hf⟩ := h.project ht
  have hu : Q * P = Q := by
    simpa only [conjTranspose_mul,hg,b.herm] using congrArg Matrix.conjTranspose (hs Q hq)
  obtain ⟨z,hz⟩ := b.scalar Q (hs Q hq) hu hi
  have hn : z ≠ 0 := by
    intro he
    have hh := hf Y hy
    rw [hz,he,zero_smul,zero_mul] at hh
    exact hne hh.symm
  rw [hz] at hq
  simpa only [inv_smul_smul₀ hn] using M.smul_mem z⁻¹ hq

end Reduction
end Kpz.ThermalCurrent
