module

public import Quench.FK.Order

/-!
# How far can a boundary change be seen?

Suppose all changes of a boundary partition occur within one component
of the larger partition. An exploration can stop as soon as that
component has no unexplored incident edge. Outside the component both
laws then agree. The comparison below works directly with the three
conditional branches of an ordered reveal.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

variable {V E : Type*}

/-- The only possible discrepancy between two partitions is inside
the larger component containing x. -/
structure Rooted (x : V) (r s : Setoid V) : Prop where
  le : r ≤ s
  outside : ∀ {u v}, ¬ s u x → s u v → r u v

def Touch (x : V) (s : Setoid V) (a : V × V) := s a.1 x ∨ s a.2 x

namespace Rooted

variable {x : V} {r s : Setoid V}

theorem merge (r : Setoid V) (a : V × V) : Rooted a.1 r (r ⊔ wire a) := by
  refine ⟨le_sup_left, fun {u v} hu h => ?_⟩
  have hl : r ≤ r ⊔ wire a := le_sup_left
  rw [after_wire r a (u,v)] at h
  rcases h with h|⟨h,_⟩|⟨h,_⟩
  · exact h
  · exact (hu (hl h)).elim
  exact (hu ((r ⊔ wire a).trans' (hl h)
    ((r ⊔ wire a).symm' (wire_le.mp le_sup_right)))).elim

theorem far {a : V × V} (ha : ¬Touch x s a) {u : V} (hu : ¬s u x) :
    ¬ (s ⊔ wire a) u x := by
  rw [after_wire s a (u,x)]
  rintro (h|⟨_,h⟩|⟨_,h⟩)
  · exact hu h
  · exact ha (Or.inr (s.symm' h))
  exact ha (Or.inl (s.symm' h))

theorem both (h : Rooted x r s) (a : V × V) : Rooted x (r ⊔ wire a) (s ⊔ wire a) := by
  have hl : s ≤ s ⊔ wire a := le_sup_left
  refine ⟨sup_le_sup_right h.le _, fun {u v} hu huv => ?_⟩
  have h₁ : ¬s u x := fun k => hu (hl k)
  have h₂ : ¬s v x := fun k => hu ((s ⊔ wire a).trans' huv (hl k))
  rw [after_wire r a (u,v)]
  rw [after_wire s a (u,v)] at huv
  rcases huv with h'|⟨ha,hb⟩|⟨ha,hb⟩
  · exact Or.inl (h.outside h₁ h')
  · exact Or.inr (Or.inl ⟨h.outside h₁ ha,h.outside h₂ hb⟩)
  exact Or.inr (Or.inr ⟨h.outside h₁ ha,h.outside h₂ hb⟩)

theorem enlarge (h : Rooted x r s) {a : V × V} (ha : Touch x s a) :
    Rooted x r (s ⊔ wire a) := by
  have hl : s ≤ s ⊔ wire a := le_sup_left
  have he : (s ⊔ wire a) a.1 a.2 := wire_le.mp le_sup_right
  have h₁ : (s ⊔ wire a) a.1 x := ha.elim (fun k => hl k)
    (fun k => (s ⊔ wire a).trans' he (hl k))
  have h₂ := (s ⊔ wire a).trans' ((s ⊔ wire a).symm' he) h₁
  refine ⟨h.le.trans hl, fun {u v} hu huv => ?_⟩
  rw [after_wire s a (u,v)] at huv
  rcases huv with h'|⟨h',_⟩|⟨h',_⟩
  · exact h.outside (fun k => hu (hl k)) h'
  · exact (hu ((s ⊔ wire a).trans' (hl h') h₁)).elim
  exact (hu ((s ⊔ wire a).trans' (hl h') h₂)).elim

end Rooted

namespace Model

variable (P : Model V E) [Finite V] [DecidableEq E]
  {x : V} {r s : Setoid V} {T : Finset E}

theorem prob_insert {e : E} (he : e ∉ T) (r : Setoid V) (a : V × V) :
    P.prob r (insert e T) a =
      (1 - P.chance r T e) * P.prob r T a +
      P.chance r T e * P.prob (r ⊔ wire (P.ends e)) T a := by
  rw [prob, mean_insert _ _ _ _ he]
  simp only [connect, links_insert, ← sup_assoc, prob]
  rfl

/-- Once the exploration has stopped, the two residual laws agree on
all connections starting outside the explored component. -/
theorem explored (h : Rooted x r s) (ht : ∀ e ∈ T, ¬Touch x s (P.ends e))
    (a : V × V) (ha : ¬s a.1 x) : P.prob s T a = P.prob r T a := by
  induction T using Finset.induction_on generalizing r s a with
  | empty =>
    have he : s a.1 a.2 ↔ r a.1 a.2 := ⟨h.outside ha, fun k => h.le k⟩
    rw [prob, prob, mean_empty, mean_empty, connect, connect, links_empty, sup_bot_eq, sup_bot_eq]
    simp [linked, he]
  | @insert e T he ih =>
    have h₀ (b) (hb : b ∈ T) := ht b (mem_insert_of_mem hb)
    have he' := ht e (mem_insert_self _ _)
    have hc : P.chance s T e = P.chance r T e := by
      rw [chance, chance, factor, factor, ih h h₀ _ (fun k => he' (Or.inl k))]
    have h₁ : ∀ b ∈ T, ¬Touch x (s ⊔ wire (P.ends e)) (P.ends b) := by
      intro b hb
      rintro (hu|hu)
      · exact Rooted.far he' (fun k => h₀ b hb (Or.inl k)) hu
      exact Rooted.far he' (fun k => h₀ b hb (Or.inr k)) hu
    rw [P.prob_insert he, P.prob_insert he, hc, ih h h₀ a ha,
      ih (h.both _) h₁ a (Rooted.far he' ha)]

/-- One end of the tested connection must be reached by the exploration.
The bound is by its connection probability in the upper law. -/
theorem explore (h : Rooted x r s) (T : Finset E) (a : V × V) :
    P.prob s T a - P.prob r T a ≤ P.prob s T (a.1,x) := by
  induction T using Finset.strongInductionOn generalizing r s with
  | _ T ih =>
    by_cases ha : s a.1 x
    · have he : P.prob s T (a.1,x) = 1 := by
        rw [prob, ← P.mean_const s T 1]
        refine P.mean_congr _ _ fun ω _ => ?_
        have h' : (s ⊔ links P.ends ω) a.1 x :=
          (show s ≤ s ⊔ links P.ends ω from le_sup_left) ha
        simp [connect, linked, h']
      rw [he]
      exact (sub_le_self _ (P.prob_mem r T a).1).trans (P.prob_mem s T a).2
    by_cases ht : ∀ e ∈ T, ¬Touch x s (P.ends e)
    · rw [P.explored h ht a ha, sub_self]
      exact (P.prob_mem _ _ _).1
    push Not at ht
    obtain ⟨e,he,ht⟩ := ht
    let U := T.erase e
    have hi : U ⊂ T := erase_ssubset he
    have h₀ := ih U hi h
    have h₁ := ih U hi (h.enlarge ht)
    have h₂ := (P.same).probability U
      (show r ≤ r ⊔ wire (P.ends e) from le_sup_left) a
    have hb := mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr (P.chance_mem s U e).2.le)
    have hh := mul_le_mul_of_nonneg_left h₁ (P.chance_mem s U e).1
    have hd := mul_le_mul_of_nonneg_left h₂ (P.chance_mem r U e).1
    have hne : e ∉ U := notMem_erase _ _
    rw [← insert_erase he, P.prob_insert hne, P.prob_insert hne, P.prob_insert hne]
    linarith

end Model

end Quench.FK
