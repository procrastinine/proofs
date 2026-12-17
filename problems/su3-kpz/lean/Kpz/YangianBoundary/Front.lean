import Kpz.YangianBoundary.Interaction
import Kpz.YangianBoundary.PartitionComparison

/-!
# Stability of one inserted register

Inserting an extra spectral factor at the front of the row affects
only boundedly many local increments. A shared clean prefix therefore
makes the price of that insertion insensitive to the rest of the row.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic

namespace Plan

variable {N d L : ℕ} [NeZero d] [NeZero L] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) (μ : ℝ)
    {S T : Plan} {x : Flows} {u : ℝ} {q : ℕ}

def front (S : Plan) (u : ℝ) : Plan := Function.update S 1 (some u)

lemma front_values (h : TwoValues S u) : TwoValues (front S u) u := by
  intro i v hv
  by_cases e : i = 1
  · subst i
    simp [front] at hv
    exact Or.inr hv.symm
  rw [front,Function.update_of_ne e] at hv
  exact h i v hv

lemma front_spacing (h : Spacing S q) (u : ℝ) : Spacing (front S u) q := by
  intro i hi j ha hb
  rw [front,Function.update_of_ne (show i ≠ 1 by omega)] at hi
  obtain ⟨t,ht,ht',he⟩ := h _ hi _ ha hb
  exact ⟨t,ht,ht',by rw [front,Function.update_of_ne (show t ≠ 1 by omega),he]⟩

def price (L : ℕ) [NeZero L] (S : Plan) (x : Flows) :=
  (system Q v μ (word L S)).value x

def insertion (u : ℝ) (L : ℕ) [NeZero L] (S : Plan) (x : Flows) :=
  price Q v μ L (front S u) x - price Q v μ L S x

lemma insertion_eq (u : ℝ) (L : ℕ) [NeZero L] (hs : Spacing S q) (x : Flows) :
    insertion Q v μ u L S x =
      FiniteRange.free (density Q v μ (front S u) x q (L := L)) -
      FiniteRange.free (density Q v μ S x q (L := L)) := by
  simp only [insertion,price,system_value,FiniteRange.free,total Q v μ hs,
    total Q v μ (front_spacing hs u)]
  ring

omit [NeZero d] in
lemma density_eq {i : Fin L} (he : ∀ j, i.val-depth q x ≤ j → j ≤ i.val → S j = T j) :
    density Q v μ S x q i = density Q v μ T x q i := by
  rw [density,density,gain,gain,
    segment_congr L (fun j hj (hj' : j < i.val+1) => he _ hj (by omega)),
    segment_congr L (fun j hj (hj' : j < i.val) => he _ hj (by omega))]

omit [NeZero d] in
lemma inserted (S : Plan) (u : ℝ) (x : Flows) (q : ℕ) :
    FiniteRange.Agree 0 (depth q x+2)
      (density Q v μ (front S u) x q (L := L)) (density Q v μ S x q) := by
  intro i hi
  rw [FiniteRange.mem_box] at hi
  exact density_eq Q v μ (fun j hj _ =>
    Function.update_of_ne (by omega : j ≠ 1) ..)

theorem stable (u : ℝ) (x : Flows) (q : ℕ) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ {L : ℕ} [NeZero L] {S T : Plan},
      Spacing S q → Spacing T q → TwoValues S u → TwoValues T u → ∀ r : ℕ,
      (∀ i, i < 2*r → S i = T i) →
      |insertion Q v μ u L S x - insertion Q v μ u L T x| ≤ C * ρ^r := by
  obtain ⟨C,ρ,hc,hp,hr,h⟩ := FiniteRange.increment_stable
    (show 1 ≤ depth q x + 2 by omega) (ceiling_nonneg Q v μ u x q)
  refine ⟨C,ρ,hc,hp,hr,?_⟩
  intro L _ S T hs ht ha hb r he
  have hR {S : Plan} (hs : Spacing S q) (ha : TwoValues S u) :=
    (finite Q v μ hs ha x (L := L)).widen (show depth q x+1 ≤ depth q x+2 by omega) le_rfl
  rw [insertion_eq Q v μ u L hs,insertion_eq Q v μ u L ht]
  refine h (hR (front_spacing hs u) (front_values ha)) (hR hs ha)
    (hR (front_spacing ht u) (front_values hb)) (hR ht hb)
    (inserted Q v μ _ _ _ _) (inserted Q v μ _ _ _ _) r ?_ ?_
  · intro i hi
    apply density_eq
    intro j _ hj
    by_cases e : j = 1
    · simp [front,e]
    rw [front,front, Function.update_of_ne e,Function.update_of_ne e,he j (by omega)]
  · exact fun i hi => density_eq Q v μ (fun j _ hj => he j (by omega))

end Plan
end Kpz.Yangian.BoundaryRow
