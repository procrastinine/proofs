module

public import Quench.FK.Separation

/-!
# Boundary comparison in a subgraph

An active edge set A contains every edge with at least one endpoint
outside the boundary set. Removing the other edges has no effect
once the boundary has been wired.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK.Model

variable {V E : Type*} {P : Model V E} {A T : Finset E} {U : Finset V}
    {r s : Setoid V} {o x y : V}

structure Region (P : Model V E) (A T : Finset E) (U : Finset V) : Prop where
  subset : A ⊆ T
  omitted : ∀ e ∈ T, e ∉ A → P.outsideEdge U e

theorem prob_root (P : Model V E) (T : Finset E) (h : r o x) (y : V) :
    P.prob r T (o,y) = P.prob r T (x,y) := by
  unfold prob
  refine P.mean_congr _ _ fun ω _ => ?_
  have he : (r ⊔ links P.ends ω) o x := (show r ≤ r ⊔ links P.ends ω from le_sup_left) h
  have e : (r ⊔ links P.ends ω) o y ↔ (r ⊔ links P.ends ω) x y :=
    ⟨fun k => Setoid.trans' _ (Setoid.symm' _ he) k,fun k => Setoid.trans' _ he k⟩
  simp only [connect,linked,e]

variable [Finite V] [DecidableEq E]

namespace Region

variable (h : Region P A T U)
include h

omit [Finite V] in
theorem restrict (a : V × V) :
    P.prob (fuse U) T a = P.prob (fuse U) A a := by
  let B := T \ A
  have he : A ∪ B = T := union_sdiff_of_subset h.subset
  have hd : Disjoint A B := disjoint_sdiff_self_right
  have hu (ω : Finset E) : P.record (fuse U) B ω = fuse U := by
    refine sup_eq_left.mpr (links_le.mpr fun e he => ?_)
    have hx := mem_sdiff.mp (mem_inter.mp he).2
    have hh := h.omitted _ hx.1 hx.2
    exact fuse_pair hh.1 hh.2
  conv_lhs => rw [← he,P.prob_cut _ hd]
  simp only [hu,P.mean_const]

theorem difference (ho : o ∈ U) (hr : r ≤ fuse U) (hs : s ≤ fuse U) (a : V × V) :
    |P.prob r A a - P.prob s T a| ≤ P.prob (fuse U) T (a.1,o) := by
  have h₁ := P.explore (fuse_root ho hr) A a
  have h₂ := P.explore (fuse_root ho hs) T a
  have h₃ := P.same.probability A hr a
  have h₄ := P.same.probability T hs a
  rw [h.restrict a,h.restrict (a.1,o)] at h₂
  rw [h.restrict a] at h₄
  rw [h.restrict (a.1,o),abs_le]
  constructor <;> linarith

end Region

end Quench.FK.Model
