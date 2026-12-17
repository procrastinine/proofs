import Kpz.ThermalCurrent.VertexMixedBound
import Kpz.ThermalCurrent.VertexTraceRotate

/-!
# Estimate of one term in the difference recurrence

The index F denotes newly marked sites. For the traced output,
some old sites contribute differences as well. Exactly one
factor of the local error is gained for each of these events.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace Sparse

variable {R : Gate α d} {E S U : Finset (Fin n)} {i : Fin n}
    {X : Obs d n} {Y : Joint α d n}

variable {D M : ℝ}


variable [NeZero d] [Nonempty α] {Q : Fin N → Obs d n}
   {g r θ μ : ℝ} {F B P L : Finset (Fin n)} {m : ℕ}

omit [NeZero d] [Nonempty α] in
theorem envelope_le (R : Gate α d) (Q : Fin N → Obs d n) (B S U : Finset (Fin n))
    (k : ℕ) (a : Fin N) :
    ‖traceSites U (mixed B S (power R (Q a) k))‖ ≤ envelope R Q B S U k :=
  norm_le_pi_norm (fun b => traceSites U (mixed B S (power R (Q b) k))) a

omit [NeZero d] [Nonempty α] in
theorem envelope_nonneg (R : Gate α d) (Q : Fin N → Obs d n) (B S U : Finset (Fin n)) (k : ℕ) :
    0 ≤ envelope R Q B S U k := norm_nonneg _

theorem LocalRules.term_bound (hr : LocalRules R g r)
    (hx : ∀ a, OnSites (B ∪ P) (Q a))
    (hp : ∀ i ∈ P, ∀ j ∈ S, i < j) (hb : Disjoint (B ∪ P) S)
    (hsize : (B ∪ S).card ≤ m) (hμ : r * (m*g) ≤ μ)
    (hu : U ⊆ S) (hf : F ⊆ S) (hl : L ⊆ U \ F) (k : ℕ) (a : Fin N) :
    ‖term R (Q a) (B ∪ P) S U F L k‖ ≤ μ^(F.card + L.card + (F ∩ U).card) *
      envelope R Q (B ∪ P) (S \ F) (U \ (F ∪ L)) k := by
  have hm : 0 ≤ μ := (mul_nonneg hr.rate (mul_nonneg (Nat.cast_nonneg _) hr.radius)).trans hμ
  have hd : Disjoint (B ∪ ((S \ F) \ U)) (F ∪ L) := by
    rw [disjoint_left] at hb ⊢
    simp only [mem_union,mem_sdiff] at *
    grind
  have hi : (B ∪ ((S \ F) \ U) ∪ (F ∪ L)).card ≤ m := by
    refine le_trans (Finset.card_le_card ?_) hsize
    intro i h
    simp only [mem_union,mem_sdiff] at *
    grind
  have hw : (F ∩ U ∪ L).card = L.card + (F ∩ U).card := by
    rw [card_union_of_disjoint,add_comm]
    rw [disjoint_left]
    simp
    grind
  have hX := projected_support (hx a) R (S \ F) (U \ (F ∪ L)) k
  have hj : ∀ i ∈ P, ∀ j ∈ F ∪ L, i < j := by
    intro i hi j hj
    refine hp _ hi _ ?_
    rcases mem_union.mp hj with h | h
    · exact hf h
    · exact hu (mem_sdiff.mp (hl h)).1
  have h₀ : F ∩ U ∪ L ⊆ F ∪ L :=
    union_subset_union inter_subset_left (subset_refl L)
  have ht : F ∪ L ⊆ F ∪ (F ∩ U ∪ L) := union_subset_union (subset_refl _) subset_union_right
  rw [term,show B ∪ P ∪ ((S \ F) \ U) = P ∪ (B ∪ ((S \ F) \ U)) by
    rw [union_comm B P,union_assoc]]
  refine (hr.mixed_bound hj hd subset_union_left h₀ ht ?_ hi hμ).trans ?_
  · intro i hi
    refine hX i ?_
    rw [disjoint_left] at hb
    simp only [mem_union,mem_sdiff] at *
    grind
  · rw [hw,← Nat.add_assoc]
    exact mul_le_mul_of_nonneg_left (envelope_le _ _ _ _ _ _ _) (pow_nonneg hm _)

end Sparse
end Kpz.ThermalCurrent
