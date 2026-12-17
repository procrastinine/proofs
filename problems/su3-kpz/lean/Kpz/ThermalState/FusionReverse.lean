import Kpz.ThermalState.FusionIncident

/-!
# Reversal of a rectangular path

The suffix transpositions at a slot act by the content of its
opposite slot. Reversing all slots therefore preserves the path
space, without fixing a particular model of a Specht module.
-/

noncomputable section

open Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Yangian Kpz.ThermalVertex
open Kpz.Profile.Scatter Matrix Finset Equiv
open scoped Topology BigOperators Kronecker

namespace Kpz.ThermalState.Fusion

variable {n d a s b m : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    {p q : Fin n}

def later {R : Type*} [Ring R] (S : Perm (Fin n) →* R) (p : Fin n) :=
  ∑ q ∈ Ioi p, S (swap q p)

theorem incident_split {R : Type*} [Ring R] (S : Perm (Fin n) →* R) (p : Fin n) :
    incident S univ p = jucys S p + later S p := by
  have hu : univ.erase p = Iio p ∪ Ioi p := by
    ext q
    simp only [mem_erase,mem_univ,and_true,mem_union,mem_Iio,mem_Ioi,ne_iff_lt_or_gt]
  rw [incident,hu,sum_union]
  · rfl
  · exact Finset.disjoint_left.mpr fun _ h k => (not_lt.mpr (mem_Iio.mp h).le) (mem_Ioi.mp k)

theorem reverse_later {R : Type*} [Ring R] (S : Perm (Fin n) →* R) (p : Fin n) :
    S Fin.revPerm * later S p = jucys S p.rev * S Fin.revPerm := by
  rw [later,jucys,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_equiv Fin.revPerm (fun j => ?_) ?_
  · change j ∈ Ioi p ↔ j.rev ∈ Iio p.rev
    simp
  intro j _
  rw [← map_mul,← map_mul]
  apply congrArg S
  apply Equiv.ext
  intro a
  change (Fin.revPerm (swap j p a)) = swap (Fin.revPerm j) (Fin.revPerm p) (Fin.revPerm a)
  simp only [swap_apply_def,Fin.revPerm.injective.eq_iff,apply_ite Fin.revPerm]

lemma rev_companion (i : Fin n) : i.rev.val + i.val + 1 = n := by
  rw [Fin.val_rev]
  omega

theorem rev_row (i : Fin (b*m)) : i.rev.divNat = i.divNat.rev := by
  have h q : (q : Fin (b*m)).modNat.val + m*q.divNat.val = q.val :=
    Nat.mod_add_div _ _
  have hr := h i.rev
  rw [Fin.modNat_rev] at hr
  apply Fin.ext
  suffices i.rev.divNat.val + i.divNat.val + 1 = b by
    rw [Fin.val_rev]
    omega
  apply Nat.eq_of_mul_eq_mul_left i.modNat.pos
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_add,Nat.mul_comm m b]
  have h₀ := rev_companion i
  have h₁ := rev_companion i.modNat
  have h₂ := h i
  omega

theorem rev_content (i : Fin (b*m)) :
    pathContents b m i.rev = (m:ℂ)-b-pathContents b m i := by
  simp only [pathContents,content,rev_row,Fin.modNat_rev]
  push_cast
  have h₁ : ((i.modNat.rev.val:ℂ) + i.modNat.val + 1) = m := by
    exact_mod_cast rev_companion i.modNat
  have h₂ : ((i.divNat.rev.val:ℂ) + i.divNat.val + 1) = b := by
    exact_mod_cast rev_companion i.divNat
  linear_combination h₁ - h₂

variable {S : Perm (Fin (b*m)) →* Mat α} {v : α → ℂ}
  (h : PathSpace S (pathContents b m) v) (hS : ∀ p q, (S (swap p q))ᴴ = S (swap p q))

include h hS

theorem PathSpace.later_action (p : Fin (b*m)) :
    later S p *ᵥ v = pathContents b m p.rev • v := by
  have hi := h.incident_action hS p
  rw [incident_split,add_mulVec,h p] at hi
  rw [rev_content,sub_smul]
  exact eq_sub_of_add_eq' hi

theorem PathSpace.reverse :
    PathSpace S (pathContents b m) (S Fin.revPerm *ᵥ v) := by
  intro p
  obtain ⟨p,rfl⟩ := Fin.revPerm.surjective p
  change jucys S p.rev *ᵥ _ = pathContents b m p.rev • _
  rw [mulVec_mulVec,← reverse_later,← mulVec_mulVec,h.later_action hS,mulVec_smul]

theorem PathSpace.imbalance (p : Fin (b*m)) :
    (later S p - jucys S p) *ᵥ v = (-2 * (slotShift p:ℂ)) • v := by
  rw [sub_mulVec,h.later_action hS,h p,← sub_smul,rev_content]
  congr 1
  simp only [slotShift,pathContents]
  push_cast
  ring

end Kpz.ThermalState.Fusion
