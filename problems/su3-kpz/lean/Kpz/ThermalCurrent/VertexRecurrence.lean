import Kpz.ThermalCurrent.VertexPartialSites
import Kpz.ThermalCurrent.VertexLeibniz

/-!
# An exact recursion for the projected differences

The old marked sites traced at the output either pass their
projection directly to the input, or are used by a difference of
the gate. The latter set is denoted by L. The only term without a
difference of a gate is the restricted channel itself.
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

variable [NeZero d] {B A L : Finset (Fin n)}

theorem trace_mixed (he : Disjoint U E) (hs : Disjoint U S) (R : Gate α d) (X : Obs d n) :
    traceSites U (mixed E S (sweep R) X) = mixed E S (sweep R) (traceSites U X) := by
  rw [mixed_apply,mixed_apply,mixed_map]
  unfold mixed
  refine Finset.sum_congr rfl fun a ha => ?_
  dsimp only
  rw [traceSites_sweep (Finset.disjoint_union_right.mpr ⟨he,hs.mono_right (mem_powerset.mp ha)⟩)]

def term (R : Gate α d) (Q : Obs d n) (B S U A L : Finset (Fin n)) (k : ℕ) :=
  traceSites ((A ∩ U) ∪ L) (mixed (B ∪ ((S \ A) \ U)) (A ∪ L) (sweep R)
    (traceSites (U \ (A ∪ L)) (mixed B (S \ A) (power R Q k))))

omit [NeZero d] in
theorem term_zero (R : Gate α d) (Q : Obs d n) (B S U : Finset (Fin n)) (k : ℕ) :
    term R Q B S U ∅ ∅ k = sweep R (B ∪ (S \ U))
      (traceSites U (mixed B S (power R Q k))) := by
  simp [term,traceSites_empty,mixed_empty]

theorem term_expand (hb : Disjoint B S) (hu : U ⊆ S)
    (R : Gate α d) (Q : Obs d n) (k : ℕ) (A : Finset (Fin n)) :
    traceSites U (mixed (B ∪ (S \ A)) A (sweep R) (mixed B (S \ A) (power R Q k))) =
      ∑ L ∈ (U \ A).powerset, term R Q B S U A L k := by
  have he : B ∪ (S \ A) = B ∪ ((S \ A) \ U) ∪ (U \ A) := by ext; simp; grind
  have hd : Disjoint A (U \ A) := by rw [disjoint_left]; simp; grind
  rw [he,mixed_expand _ hd,LinearMap.sum_apply,map_sum]
  refine Finset.sum_congr rfl fun L hL => ?_
  have hl := mem_powerset.mp hL
  have hp : U = (A ∩ U ∪ L) ∪ (U \ (A ∪ L)) := by ext; simp; grind
  have hr : Disjoint (A ∩ U ∪ L) (U \ (A ∪ L)) := by rw [disjoint_left]; simp; grind
  have hj : Disjoint (U \ (A ∪ L)) (B ∪ ((S \ A) \ U)) := by
    rw [disjoint_left] at hb ⊢
    simp
    grind
  have ht : Disjoint (U \ (A ∪ L)) (A ∪ L) := by rw [disjoint_left]; simp
  nth_rw 1 [hp]
  rw [traceSites_union hr,trace_mixed hj ht]
  rfl

theorem recurrence (hb : Disjoint B S) (hu : U ⊆ S)
    (R : Gate α d) (Q : Obs d n) (k : ℕ) :
    traceSites U (mixed B S (power R Q (k+1))) =
      ∑ A ∈ S.powerset, ∑ L ∈ (U \ A).powerset, term R Q B S U A L k := by
  rw [mixed_power_next,map_sum]
  exact Finset.sum_congr rfl fun A _ => term_expand hb hu R Q k A

end Sparse
end Kpz.ThermalCurrent
