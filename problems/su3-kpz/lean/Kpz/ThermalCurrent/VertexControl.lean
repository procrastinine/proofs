import Kpz.ThermalCurrent.VertexRecurrence
import Kpz.ThermalTransport.DifferenceStep

/-!
# Bounds for selected sites with and without a free prefix

The restricted estimate uses contraction on a small set. For sites
before the first selected site on the left, the unrestricted gates
can be kept at cost one.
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

variable {B : Finset (Fin n)} {x J : ℕ} {θ μ : ℝ} {Q : Fin N → Obs d n}

def bondSites (hx : x+2 ≤ n) : Finset (Fin n) := {⟨x,by omega⟩,⟨x+1,hx⟩}

theorem bondSites_card (hx : x+2 ≤ n) : (bondSites hx).card = 2 := by
  simp [bondSites]

structure Control (R : Gate α d) (Q : Fin N → Obs d n) (B : Finset (Fin n))
    (J : ℕ) (θ μ : ℝ) : Prop where
  near : ∀ S : Finset (Fin n), Disjoint B S → S.card ≤ J+1 → ∀ U ⊆ S, ∀ k,
    envelope R Q B S U (k+1) ≤ diffStep θ μ (envelope R Q B) S U k
  far : ∀ i : Fin n, ∀ S : Finset (Fin n), Disjoint (B ∪ Iio i) S → S.card ≤ J+1 →
    ∀ U ⊆ S, ∀ k, envelope R Q (B ∪ Iio i) S U (k+1) ≤
      diffStep 1 μ (envelope R Q (B ∪ Iio i)) S U k
  support : ∀ E : Finset (Fin n), B ⊆ E → ∀ k a, OnSites E (power R (Q a) k E)

theorem OnSites.mono (hx : OnSites E X) (h : E ⊆ S) : OnSites S X :=
  fun i hi => hx i (notMem_mono h hi)

theorem OnSites.mixed {F : Finset (Fin n) → Obs d n} (hs : ∀ D, B ⊆ D → OnSites D (F D))
    (hB : B ⊆ E) (S : Finset (Fin n)) :
    OnSites (E ∪ S) (Sparse.mixed E S F) := by
  intro i hi
  refine MU.comm_sum _ _ fun D hD => MU.comm_smul _ _ ?_
  exact ((hs (E ∪ D) (hB.trans subset_union_left)).mono
    (union_subset_union (subset_refl E) (mem_powerset.mp hD))) i hi

theorem mixed_support (h : Control R Q B J θ μ) (hB : B ⊆ E)
    (S : Finset (Fin n)) (k : ℕ) (a : Fin N) :
    OnSites (E ∪ S) (mixed E S (power R (Q a) k)) :=
  OnSites.mixed (fun D hD => h.support D hD k a) hB S

end Sparse
end Kpz.ThermalCurrent
