import Kpz.ThermalCurrent.VertexRayScores

/-!
# A path criterion using both edge obstructions

A spin transition requires a difference of Euclidean length at most
that of a long root. For the shorter differences, nonzero brackets
are tested against the source and target highest weights. These
three tests force every edge to be a single step on the given path.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Filter Kpz.ThermalVertex Kpz.ThermalRegister

variable {I I₀ L J : Type} [Fintype I] [Fintype I₀] [Fintype L] [Fintype J]
    {m s t : ℕ} {ω ρ : L → ℝ} {ν : Fin (m+1) → L → ℝ}
    {Γ : LongRoots I L} {Γ₀ : LongRoots I₀ L}
    {U : RootBasis V L J} {W : Rep G (Fin n)} {R : RootBasis W L J}

open Branching
open scoped ComplexOrder

namespace ShortRoot

variable {η ξ μ : L → ℝ} {X Y : One d}
    {x : Matrix (Fin d) Unit ℂ} {z w : Matrix Unit (Fin d) ℂ}


variable {E F : One d} {u : L → ℝ} {i j k p : J} {y : Matrix (Fin d) Unit ℂ}


variable {r m' : ℕ}

namespace Data

variable {D : Data r m'} {e : Fin r ≃ J} (P : D.Path) (h : D.Realized U e)
    (H : RootFrame U ρ)

variable {F : Type} [Fintype F] {T : TensorSquare V F} {wt : F → L → ℝ}
    (C : T.pair.HighestSectors U U.H U.E wt)
    {f : F ↪ Fin m'} (hf : ∀ j, wt j = D.jointWeight U e (D.label (f j)))
    {a b : F}

include P h H C hf

lemma Realized.obstructed (he : T.pair.graph.Adj a b) {i j k : Fin r}
    (ht : D.obstruction (f a) (f b) i j k) : False := by
  obtain ⟨h₁,h₂⟩ := ht
  have hw : wt a - wt b = U.rootWeight (e i) := by
    rw [hf,hf,jointWeight,jointWeight,add_sub_add_left_eq_sub]
    have hw := h.addition P h₁
    rw [vector_root] at hw
    rw [hw,add_sub_cancel_left]
  rcases h₂ with ⟨hc,hz⟩|⟨hc,hz⟩
  · apply Reduction.edge_pairing H C he hw (h.bracket P H hc)
    apply (mul_eq_zero.mp (show (D.scale:ℝ) * _ = 0 from ?_)).resolve_left (positive P).ne'
    rw [hf,h.pair,hz,Int.cast_zero]
  apply Reduction.source_pairing H C he hw (h.bracket P H hc)
  apply (mul_eq_zero.mp (show (D.scale:ℝ) * _ = 0 from ?_)).resolve_left (positive P).ne'
  rw [hf,h.pair,hz,Int.cast_zero]

lemma Realized.step_bound (he : T.pair.graph.Adj a b) : (f b).val ≤ (f a).val + 1 := by
  have : Nonempty J := ⟨e D.highest⟩
  by_contra! hh
  rcases P.step _ _ hh with h₁|⟨i,j,k,ht⟩|⟨i,j,k,ht⟩
  · obtain ⟨u,hu⟩ := H.chamber
    have hl := C.length_bound H.positive.ne' hu H.short he
    rw [hf,hf,jointWeight,jointWeight,add_sub_add_left_eq_sub] at hl
    have hp := mul_le_mul_of_nonneg_left hl (positive P).le
    rw [h.length,mul_comm _ (2:ℝ)] at hp
    exact h₁.not_ge (by exact_mod_cast hp)
  · exact h.obstructed P H C hf he ht
  exact h.obstructed P H C hf he.symm ht

theorem Realized.step (he : T.pair.graph.Adj a b) :
    (f a).val = (f b).val + 1 ∨ (f b).val = (f a).val + 1 := by
  have h₁ := h.step_bound P H C hf he
  have h₂ := h.step_bound P H C hf he.symm
  have h₃ := f.injective.ne he.ne
  omega

end Data
end ShortRoot
end Kpz.ThermalCurrent
