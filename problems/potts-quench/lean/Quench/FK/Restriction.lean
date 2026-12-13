module

public import Quench.FK.Cut

/-!
# Removing the disclosed vertices

A chart may have its own vertex and edge labels. After the exterior is
disclosed, restriction of the induced partition to the vertices of the
chart suffices for every inner expectation. Extra components multiply
all weights by a common factor.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

variable {V W E F : Type*}

theorem comap_wire (v : W → V) (r : Setoid V) (a : W × W) :
    (r ⊔ wire (Prod.map v v a)).comap v = r.comap v ⊔ wire a := by
  apply Setoid.ext
  intro x y
  rw [Setoid.comap_rel, after_wire r _ (v x, v y), after_wire (r.comap v) _ (x,y)]
  rfl

theorem sum_mapped (e : F ↪ E) (A : Finset F) (f : Finset E → ℝ) :
    ∑ x ∈ (A.map e).powerset, f x = ∑ y ∈ A.powerset, f (y.map e) := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp
  | @insert b s hb ih =>
    have hn : e b ∉ s.map e := by simpa using hb
    rw [map_insert, sum_powerset_insert hn, sum_powerset_insert hb, ih,
      ih (fun x => f (insert (e b) x))]
    simp only [map_insert]

namespace Model

/-- An interior graph with the inherited edge weights. The vertex map may
identify vertices, in which case those identifications appear on the cut. -/
structure Chart (P : Model V E) (Q : Model W F) (v : W → V) (e : F ↪ E)
    (A : Finset F) : Prop where
  q : P.q = Q.q
  ends : ∀ b ∈ A, P.ends (e b) = Prod.map v v (Q.ends b)
  odds : ∀ b ∈ A, P.odds (e b) = Q.odds b

namespace Chart

variable {P : Model V E} {Q : Model W F} {v : W → V} {e : F ↪ E}
  {A : Finset F} (h : Chart P Q v e A) (r : Setoid V)

include h

theorem restrict_links {ω : Finset F} (hω : ω ⊆ A) :
    (r ⊔ links P.ends (ω.map e)).comap v = r.comap v ⊔ links Q.ends ω := by
  induction ω using Finset.induction_on with
  | empty => simp
  | @insert b s _ ih =>
    obtain ⟨hb, hs⟩ := insert_subset_iff.mp hω
    rw [map_insert, links_insert, links_insert, h.ends b hb, ← sup_assoc, ← sup_assoc,
      sup_right_comm r, comap_wire, ih hs, sup_right_comm]

theorem connectivity {ω : Finset F} (hω : ω ⊆ A) (a : W × W) :
    P.connect r (Prod.map v v a) (ω.map e) = Q.connect (r.comap v) a ω := by
  unfold connect
  rw [← h.restrict_links r hω]
  rfl

variable [Finite V] [Finite W]

theorem count {ω : Finset F} (hω : ω ⊆ A) :
    components (r ⊔ links P.ends (ω.map e)) + components (r.comap v) =
      components (r.comap v ⊔ links Q.ends ω) + components r := by
  induction ω using Finset.induction_on with
  | empty => simp [add_comm]
  | @insert b s _ ih =>
    obtain ⟨hb, hs⟩ := insert_subset_iff.mp hω
    rw [map_insert, links_insert, links_insert, h.ends b hb, ← sup_assoc, ← sup_assoc,
      sup_right_comm r, sup_right_comm (r.comap v)]
    let u := r ⊔ links P.ends (s.map e)
    let t := r.comap v ⊔ links Q.ends s
    let a := Q.ends b
    have hc : u (v a.1) (v a.2) ↔ t a.1 a.2 := by
      change (u.comap v) a.1 a.2 ↔ _
      rw [h.restrict_links r hs]
    specialize ih hs
    change components (u ⊔ wire (Prod.map v v a)) + _ =
      components (t ⊔ wire a) + _
    by_cases hx : t a.1 a.2
    · rw [sup_eq_left.mpr (wire_le.mpr (hc.mpr hx)), sup_eq_left.mpr (wire_le.mpr hx)]
      exact ih
    · have h₁ := merge_components u (Prod.map v v a) (mt hc.mp hx)
      have h₂ := merge_components t a hx
      change components u + _ = components t + _ at ih
      omega

theorem weight {ω : Finset F} (hω : ω ⊆ A) :
    P.weight r (ω.map e) * Q.q ^ components (r.comap v) = Q.weight (r.comap v) ω *
      P.q ^ components r := by
  have hm : P.openProd (ω.map e) = Q.openProd ω := by
    unfold openProd
    rw [prod_map]
    exact prod_congr rfl fun b hb => h.odds b (hω hb)
  rw [Model.weight, Model.weight, hm, h.q, mul_assoc, mul_assoc, ← pow_add, ← pow_add,
    h.count r hω]

theorem total (f : Finset E → ℝ) :
    P.total r (A.map e) f * Q.q ^ components (r.comap v) =
      Q.total (r.comap v) A (fun ω => f (ω.map e)) * P.q ^ components r := by
  unfold Model.total
  rw [sum_mapped, sum_mul, sum_mul]
  refine sum_congr rfl fun ω hω => ?_
  rw [mul_right_comm, h.weight r (mem_powerset.mp hω), mul_right_comm]

theorem mean (f : Finset E → ℝ) :
    P.mean r (A.map e) f = Q.mean (r.comap v) A (fun ω => f (ω.map e)) := by
  have hz : P.Z r (A.map e) * Q.q ^ components (r.comap v) =
      Q.Z (r.comap v) A * P.q ^ components r := h.total r (fun _ => 1)
  unfold Model.mean
  rw [← mul_div_mul_right _ _ (pow_ne_zero (components (r.comap v)) Q.q_pos.ne'), hz,
    h.total, mul_div_mul_right _ _ (pow_ne_zero (components r) P.q_pos.ne')]

theorem prob (a : W × W) :
    P.prob r (A.map e) (Prod.map v v a) = Q.prob (r.comap v) A a := by
  unfold Model.prob
  rw [h.mean r]
  exact Q.mean_congr _ _ fun ω hω => h.connectivity r hω a

theorem prob_cut [DecidableEq E] {B : Finset E} (hd : Disjoint (A.map e) B) (a : W × W) :
    P.prob r (A.map e ∪ B) (Prod.map v v a) =
      P.mean r (A.map e ∪ B)
        (fun x => Q.prob ((P.record r B x).comap v) A a) := by
  rw [Model.prob_cut _ _ hd]
  exact P.mean_congr _ _ fun _ _ => h.prob _ a

end Chart
end Model

end Quench.FK
