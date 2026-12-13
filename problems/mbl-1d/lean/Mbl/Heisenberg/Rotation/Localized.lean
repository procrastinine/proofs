module

public import Mbl.Heisenberg.Rotation.Tail
public import Mbl.Heisenberg.Collar.Tensor

/-!
# Localization of the changes of basis

Outside the chain of cells, act by the identity. Uniformity in that
exterior volume lets us use the same change of basis in every chain
containing the interval.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Finset Real Mbl.Memory
open scoped Matrix.Norms.L2Operator Classical

variable {b : Grid} {M : Finset Span} {I : Span} {K W : ℝ}
  {d : Data b} {ω : Sample} {U S : Op b.volume}

structure Localized (b : Grid) (M : Finset Span) (K : ℝ) (U : Op b.volume) : Prop where
  unitary : U ∈ unitary (Op b.volume)
  charge : Commute U b.total
  tail : ∀ (Λ : Finset ℤ) (h : b.volume ⊆ Λ) (e : Bool),
    Tail b M K e (coords (embed h U) (exchange Λ (b.boundary e)))

lemma Data.Initial.localized (h : d.Initial W ω) (hK : 1 ≤ K) :
    ∃ U : Op b.volume, Localized b ∅ K U ∧
      coords U ((W⁻¹ : ℝ) • H b.volume W ω) =
        realDiag (d.diagonal ω) + d.perturbation ω := by
  obtain ⟨U,hu,hc,he,hs⟩ := h
  refine ⟨U,⟨hu,hc,?_⟩,he⟩
  intro Λ k e
  apply Tail.initial hK
  · rw [coords_norm (Collar.unitary_embed k hu)]
    exact exchange_norm_le _ _
  cases e
  · exact (hs Λ k).1
  exact (hs Λ k).2

theorem Localized.turn (h : Localized b M K U) (hn : I ∉ M) (hi : I.Valid b) (hK : 1 ≤ K)
    (hu : star S = -S) (hc : Commute S b.total) (hs : Supported ((I.outer b).sites b) S)
    (he : ‖S‖ ≤ exp (-49000*K*I.len)) : Localized b (insert I M) K (U * rotate S) := by
  have hv := rotate_unitary hu
  refine ⟨(_root_.unitary _).mul_mem h.unitary hv,h.charge.mul_left (rotate_commute hc),?_⟩
  intro Λ k e
  rw [map_mul,Collar.coords_compose]
  refine (h.tail Λ k e).turn hn hi hK (Collar.unitary_embed k hv) ((rotate_supported hs).embed k) ?_
  rw [←map_one (embed k),←map_sub]
  exact (norm_embed_le k _).trans ((rotate_norm hu).trans he)

end Mbl.Heisenberg.Rotation

