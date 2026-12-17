import Kpz.Yangian.MixedLegs

/-!
# Covariance of the simultaneous change of basis

The partial traces of an invariant variation are invariant. Subtracting
them leaves a commutator with a matrix on the two auxiliary factors.
Its commutator with the total spin fixes all entries of both gates,
so it is scalar and vanishes by taking the trace.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Yangian.Mixed

variable {α β γ : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
  {I J : Type}

open Kpz.Profile.Cut

def entries (A : I → PairM α γ) (i : I × γ × γ) : Mat α := entry i.2.1 i.2.2 (A i.1)

lemma center [Nonempty α] {X : Mat α} (hx : ∃ z : ℂ, X = z • 1) (ht : trace X = 0) :
    X = 0 := by
  obtain ⟨z,rfl⟩ := hx
  rw [trace_smul,trace_one,smul_eq_mul] at ht
  rw [(mul_eq_zero.mp ht).resolve_right (by exact_mod_cast Fintype.card_ne_zero),zero_smul]

lemma ad_covariant {X T A : Mat α} (h : Commute A T) (g : Commute (adM X A) T) :
    Commute (adM X T) A := by
  apply sub_eq_zero.mp
  exact (double_ad X T A h.symm).trans (ad_eq_zero g.eq)

lemma joint [Nonempty α] [Nonempty β]
    {A : I → PairM α γ} {B : J → PairM β γ}
    (ha : ScalarComm (entries A)) (hb : ScalarComm (entries B)) (X : PairM α β)
    (hx : ∀ i, Commute (firstTwo α β γ X) (left α β γ (A i)))
    (hy : ∀ j, Commute (firstTwo α β γ X) (right α β γ (B j))) :
    ∃ z : ℂ, X = z • 1 := by
  apply joint_scalar ha hb
  · rintro ⟨i,p,q⟩
    have h := congrArg (entry p q) (hx i).eq
    rw [entry_aux_mul,entry_mul_aux,entry_extend] at h
    exact h
  · rintro ⟨j,p,q⟩
    have h := congrArg (entry p q) (hy j).eq
    rw [entry_aux_mul,entry_mul_aux,entry_extend] at h
    exact h

lemma invariant_change [Nonempty α] [Nonempty β]
    {A : I → PairM α γ} {B : J → PairM β γ}
    (ha : ScalarComm (entries A)) (hb : ScalarComm (entries B))
    {X T : PairM α β} {S : Mat γ}
    (hx : ∀ i, Commute (left α β γ (A i)) (pair T S))
    (hy : ∀ j, Commute (right α β γ (B j)) (pair T S))
    (hxa : ∀ i, Commute (adM (firstTwo α β γ X) (left α β γ (A i))) (pair T S))
    (hyb : ∀ j, Commute (adM (firstTwo α β γ X) (right α β γ (B j))) (pair T S)) :
    Commute X T := by
  have he : firstTwo α β γ (adM X T) = adM (firstTwo α β γ X) (pair T S) :=
    (left_pair T S X).symm
  apply sub_eq_zero.mp
  apply center (joint ha hb (adM X T)
    (fun i => he.symm ▸ ad_covariant (hx i) (hxa i))
    (fun j => he.symm ▸ ad_covariant (hy j) (hyb j)))
  rw [ad_apply,trace_sub,trace_mul_comm,sub_self]

def Compatible (A : I → PairM α γ) (B : J → PairM β γ)
    (C : I → PairM (α × β) γ) (D : J → PairM (α × β) γ) : Prop :=
  ∀ i j p q r s, adM (entry p q (C i)) (siteHom α β (entry r s (B j))) =
    adM (entry r s (D j)) (auxHom α β (entry p q (A i)))

theorem separate [Nonempty α] [Nonempty β]
    {A : I → PairM α γ} {B : J → PairM β γ}
    (ha : ScalarComm (entries A)) (hb : ScalarComm (entries B))
    {C : I → PairM (α × β) γ} {D : J → PairM (α × β) γ}
    (h : Compatible A B C D) :
    ∃ X : PairM α β,
      (∀ i, C i = adM (firstTwo α β γ X) (left α β γ (A i)) +
        left α β γ (action γ trRL (C i))) ∧
      (∀ j, D j = adM (firstTwo α β γ X) (right α β γ (B j)) +
        right α β γ (action γ trLL (D j))) := by
  obtain ⟨X,hx,hy⟩ := split ha hb (entries C) (entries D)
    (fun i j => h i.1 j.1 i.2.1 i.2.2 j.2.1 j.2.2)
  refine ⟨X,fun i => ext_entry fun p q => ?_,fun j => ext_entry fun r s => ?_⟩
  · rw [map_add,aux_ad_entry,entry_extend,entry_extend,entry_action]
    exact hx (i,p,q)
  · rw [map_add,aux_ad_entry,entry_extend,entry_extend,entry_action]
    exact hy (j,r,s)

theorem compatible_change [Nonempty α] [Nonempty β]
    {A : I → PairM α γ} {B : J → PairM β γ}
    (ha : ScalarComm (entries A)) (hb : ScalarComm (entries B))
    {C : I → PairM (α × β) γ} {D : J → PairM (α × β) γ}
    {X : PairM α β} {T : Mat α} {U : Mat β} {S : Mat γ}
    (hx : ∀ i, C i = adM (firstTwo α β γ X) (left α β γ (A i)) +
        left α β γ (action γ trRL (C i)))
    (hy : ∀ j, D j = adM (firstTwo α β γ X) (right α β γ (B j)) +
        right α β γ (action γ trLL (D j)))
    (hA : ∀ i, Commute (A i) (pair T S)) (hB : ∀ j, Commute (B j) (pair U S))
    (hC : ∀ i, Commute (C i) (pair (pair T U) S))
    (hD : ∀ j, Commute (D j) (pair (pair T U) S)) :
    Commute X (pair T U) := by
  refine invariant_change ha hb (fun i => left_commutes U (hA i))
    (fun j => right_commutes T (hB j)) (fun i => ?_) (fun j => ?_)
  · rw [eq_sub_of_add_eq (hx i).symm]
    exact (hC i).sub_left (left_commutes U (trR_commutes (hC i)))
  · rw [eq_sub_of_add_eq (hy j).symm]
    exact (hD j).sub_left (right_commutes T (trL_commutes (hD j)))

end Kpz.Yangian.Mixed
