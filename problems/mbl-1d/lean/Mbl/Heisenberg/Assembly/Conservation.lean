module

public import Mbl.Heisenberg.Assembly.Controlled

/-!
# Spin conservation under changes of volume and control

For an operator on the active sites, the ambient spin count differs
from the embedded count by a sum of commuting diagonal operators.
Consequently sectorwise conservation implies conservation on the
whole chain. The same decomposition recovers conservation in each
control sector.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Matrix Finset Mbl.Memory
open scoped Matrix.Norms.L2Operator

variable {Λ Γ I M : Finset ℤ} {i : ℤ} {A : Op Λ}

lemma commute_number_of_Z (h : Commute A (Z Λ i)) : Commute A (number Λ i) := by
  unfold number
  split
  · exact ((Commute.one_right _).add_right h).smul_right _
  · exact Commute.zero_right _

lemma totalUp_eq_left (Λ : Finset ℤ) (x : ℤ) (hx : ∀ i ∈ Λ, i ≤ x) :
    totalUp Λ = left Λ x := by
  rw [left_eq_sum,filter_true_of_mem hx]

lemma Grid.total_eq (b : Grid) : b.total = totalUp b.volume :=
  (totalUp_eq_left _ _ fun _ h => (b.mem_volume.mp h).2).symm

lemma exchange_total (Λ : Finset ℤ) (i : ℤ) :
    Commute (exchange Λ i) (totalUp Λ) := by
  obtain ⟨x,hx⟩ := (insert i Λ).bddAbove
  rw [totalUp_eq_left Λ (x+1) (fun j hj =>
    (hx (mem_insert_of_mem hj)).trans (by omega))]
  have hi := hx (mem_insert_self i Λ)
  exact exchange_commute_left _ (by omega)

lemma bonds_total (Λ : Finset ℤ) : Commute (bonds Λ) (totalUp Λ) :=
  Commute.sum_left _ _ _ fun i _ => exchange_total Λ i

lemma bonds_adjoint (Λ : Finset ℤ) : IsSelfAdjoint (bonds Λ) := by
  unfold IsSelfAdjoint bonds
  rw [star_sum]
  exact sum_congr rfl fun i _ => exchange_selfAdjoint Λ i

lemma total_split (h : I ⊆ Λ) :
    embed h (totalUp I) + ∑ i ∈ Λ \ I, number Λ i = totalUp Λ := by
  have he : embed h (totalUp I) = ∑ i ∈ I, number Λ i := by
    rw [totalUp,map_sum]
    refine sum_congr rfl fun i hi => ?_
    simp only [number,ite_eq_left hi,ite_eq_left (h hi),map_smul,map_add,map_one,embed_Z h hi]
  rw [he,add_comm,sum_sdiff h]

lemma total_commute_iff (h : I ⊆ Λ) (ha : ∀ i ∉ I, Commute A (Z Λ i)) :
    Commute A (totalUp Λ) ↔ Commute A (embed h (totalUp I)) := by
  have hc : Commute A (∑ i ∈ Λ \ I, number Λ i) :=
    Commute.sum_right _ _ _ fun i hi => commute_number_of_Z (ha i (mem_sdiff.mp hi).2)
  rw [← total_split h]
  constructor
  · intro he
    simpa using he.sub_right hc
  · exact fun he => he.add_right hc

lemma embed_total (h : Λ ⊆ Γ) (ha : Commute A (totalUp Λ)) :
    Commute (embed h A) (totalUp Γ) := by
  apply (total_commute_iff h (fun _ hi =>
    (embed_supported h A).commute (Z_supported _ _) (disjoint_singleton_right.mpr hi))).mpr
  exact ha.map (embed h)

lemma controlled_total (hd : Disjoint I M) (h : I ∪ M ⊆ Λ)
    (U : Config M → Op I) (hu : ∀ z, Commute (U z) (totalUp I)) :
    Commute (controlled hd h U) (totalUp Λ) := by
  have hc : Commute U (fun _ => totalUp I) := funext fun z => (hu z).eq
  have he := hc.map (controlled hd h)
  rw [controlled_const] at he
  exact (total_commute_iff _ (fun _ hi => controlled_Z hd h U hi)).mpr he

end Mbl.Heisenberg.Rotation
