module

public import Quench.FK.Fuse
public import Quench.FK.Restriction
public import Quench.FK.Reach

/-!
# Deleting the exterior of a wired separator

If every edge crossing into the exterior meets a fixed wired set,
the whole exterior may be joined to that set without changing the
probability of reaching it from the inside.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

variable {V E : Type*} {S U : Finset V} {o x : V} {r : Setoid V}

def clampTo (o : V) (S U : Finset V) (y : V) :=
  if y ∈ U ∧ y ∉ S then o else y

theorem clamp_fixed (hx : x ∈ U → x ∈ S) : clampTo o S U x = x := by
  rw [clampTo,ite_eq_right (fun h => h.2 (hx h.1))]

theorem clamp_comap (ho : o ∈ S) (hs : S ⊆ U)
    (hr : fuse S ≤ r) (hr' : r ≤ fuse U) :
    r.comap (clampTo o S U) = fuse U := by
  have he (x : V) (hx : x ∈ U) : clampTo o S U x ∈ S := by
    unfold clampTo
    split
    · exact ho
    next hh => exact not_not.mp (fun h => hh ⟨hx,h⟩)
  refine le_antisymm (fun a b h => ?_) (fun a b h => ?_)
  · have h₁ : fuse U (clampTo o S U a) (clampTo o S U b) := hr' h
    have h₂ (x : V) : fuse U (clampTo o S U x) x := by
      by_cases hx : x ∈ U
      · exact fuse_pair (hs (he _ hx)) hx
      rw [clamp_fixed (fun h => (hx h).elim)]
    exact (fuse U).trans' ((fuse U).symm' (h₂ _)) ((fuse U).trans' h₁ (h₂ _))
  rcases h with rfl|⟨ha,hb⟩
  · exact Setoid.refl' _ _
  exact hr (fuse_pair (he a ha) (he b hb))

namespace Model

variable [Finite V] [DecidableEq E] (P : Model V E) {T A : Finset E}

def separates (S U : Finset V) (T : Finset E) : Prop :=
  ∀ e ∈ T, (P.ends e).1 ∈ U ∧ (P.ends e).2 ∈ U ∨
    ((P.ends e).1 ∈ U → (P.ends e).1 ∈ S) ∧ ((P.ends e).2 ∈ U → (P.ends e).2 ∈ S)

def outsideEdge (U : Finset V) (e : E) := (P.ends e).1 ∈ U ∧ (P.ends e).2 ∈ U

theorem prob_inside (ho : o ∈ S) (hs : S ⊆ U) (hx : x ∈ U → x ∈ S)
    (hr : fuse S ≤ r) (hr' : r ≤ fuse U)
    (hsep : P.separates S U T) :
    P.prob r T (o,x) = P.prob (fuse U) (T.filter (fun e => ¬ P.outsideEdge U e)) (o,x) := by
  let A := T.filter (fun e => ¬ P.outsideEdge U e)
  let B := T \ A
  have hd : Disjoint A B := disjoint_sdiff_self_right
  have he : A ∪ B = T := union_sdiff_of_subset (filter_subset _ _)
  let v := clampTo o S U
  have hc : Chart P P v (Function.Embedding.refl _) A := by
    refine ⟨rfl,fun e he => ?_,fun _ _ => rfl⟩
    obtain ⟨he,ha⟩ := mem_filter.mp he
    obtain ⟨h₁,h₂⟩ := (hsep e he).resolve_left ha
    exact Prod.ext (clamp_fixed h₁).symm (clamp_fixed h₂).symm
  have hm (ω : Finset E) : P.prob (P.record r B ω) A (o,x) = P.prob (fuse U) A (o,x) := by
    have hh : P.record r B ω ≤ fuse U := by
      refine sup_le hr' (links_le.mpr fun e he => ?_)
      obtain ⟨he,ha⟩ := mem_sdiff.mp (mem_inter.mp he).2
      have hu : P.outsideEdge U e := not_not.mp fun h => ha (mem_filter.mpr ⟨he,h⟩)
      exact fuse_pair hu.1 hu.2
    have hp := hc.prob (P.record r B ω) (o,x)
    have hu : (P.record r B ω).comap v = fuse U := clamp_comap ho hs (hr.trans le_sup_left) hh
    rw [hu] at hp
    simpa only [map_refl,Prod.map,v,clamp_fixed hx,clamp_fixed (x:=o) (fun _ => ho)] using hp
  conv_lhs => rw [← he,P.prob_cut _ hd]
  simp only [hm,P.mean_const]
  rfl

theorem prob_separation (ho : o ∈ S) (hs : S ⊆ U) (hx : x ∈ U → x ∈ S)
    (hsep : P.separates S U T) :
    P.prob (fuse S) T (o,x) = P.prob (fuse U) T (o,x) := by
  rw [P.prob_inside ho hs hx le_rfl (fuse_mono hs) hsep,
    P.prob_inside ho hs hx (fuse_mono hs) le_rfl hsep]

end Model

end Quench.FK
