module

public import Mbl.Localization.Heavy.Hierarchy

/-!
# Separating gates that cross a cut

Remove the gates crossing the cut whose supports leave a prescribed
neighborhood. The remaining unitary is the product of a left unitary,
a right unitary, and one unitary supported on that neighborhood.
The result applies to arbitrary partitions of the sites.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Heavy

open Matrix Finset Mbl.Memory Mbl.Memory.ProductSystem Mbl.Memory.Ising
open scoped Matrix.Norms.L2Operator ComplexConjugate Topology


open Circuit

variable {I : Type*} [DecidableEq I] [Fintype I] {σ : I → Type*}
    [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)]
    {M S : Finset I} {l : List (Gate σ)}

namespace Hierarchy

/-- The support meets both sides of the cut. -/
def crosses (M S : Finset I) := ¬ S ⊆ M ∧ ¬ S ⊆ univ \ M

lemma crosses_mono (M : Finset I) : Monotone (crosses M) := by
  intro S T hst hs
  exact ⟨fun h => hs.1 (hst.trans h),fun h => hs.2 (hst.trans h)⟩

/-- Keep all one-sided gates, and crossing gates supported on S. -/
def keepCut (M S : Finset I) (x : Gate σ) := ¬ crosses M x.support ∨ x.support ⊆ S

def cutTail (l : List (Gate σ)) (M S : Finset I) := cost Gate.op (keepCut M S) l

lemma one_sided (h : ∀ x ∈ l, ¬ crosses M x.support) :
    ∃ A B : Op σ, OnSites M A ∧ OnSites (univ \ M) B ∧ product Gate.op l = A*B := by
  let p := fun x : Gate σ => x.support ⊆ M
  have hs (x) (hx : x ∈ l) (hn : ¬p x) : x.support ⊆ univ \ M :=
    not_not.mp (fun ho => h x hx ⟨hn,ho⟩)
  have hd : Disjoint M (univ \ M) := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi
  refine ⟨_,_,?_,?_,regroup l p ?_⟩
  · exact product_supported fun _ hx => (mem_retain.mp hx).2
  · exact product_supported fun x hx => hs x (mem_retain.mp hx).1 (mem_retain.mp hx).2
  · intro x _ y hy hx hn
    exact (x.controlled.toOnSites.mono hx).commute
      (y.controlled.toOnSites.mono (hs y hy hn)) hd

theorem cut_factors (h : Hierarchy l) (M S : Finset I) :
    ∃ A B C : Op σ, OnSites M A ∧ OnSites (univ \ M) B ∧ OnSites S C ∧
      product Gate.op (retain (keepCut M S) l) = A*B*C := by
  let r := retain (keepCut M S) l
  let p := selected r (crosses M)
  let far := retain (fun x => ¬ p x) r
  have hn (x) (hx : x ∈ far) : ¬ crosses M x.support :=
    fun hc => (mem_retain.mp hx).2 (self_selected (mem_retain.mp hx).1 hc)
  obtain ⟨A,B,ha,hb,hs⟩ := one_sided hn
  have ht : OnSites S (product Gate.op (retain p r)) := by
    refine product_supported fun x hx => selected_support ?_ (mem_retain.mp hx).2
    intro y hy hc
    exact (mem_retain.mp hy).2.resolve_left (not_not.mpr hc)
  refine ⟨A,B,_,ha,hb,ht,?_⟩
  rw [← hs]
  exact ((h.retain_hierarchy _).factors (crosses_mono M)).2

end Hierarchy

end Mbl.Localization.Heavy
