module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Linarith

/-!
# Disjoint routes in a wire graph

A wire has two endpoints. The order is only a sign convention and
parallel wires are allowed. We prove the cut theorem directly for this
representation, so routing through a gate need not respect the time
ordering of its legs.
-/

@[expose] public section

noncomputable section

open Finset

namespace Monitored

structure Wiring (V E : Type*) where
  a : E → V
  b : E → V
  input : V
  output : V
  distinct : input ≠ output

namespace Wiring

variable {V E : Type*} [DecidableEq V] [Fintype E] (G : Wiring V E)

/-- Incidence with a chosen sign at the first endpoint. -/
def coeff (v : V) (e : E) : ℤ :=
  (if G.a e = v then 1 else 0) - (if G.b e = v then 1 else 0)

def div (f : E → ℤ) (v : V) : ℤ := ∑ e, f e * G.coeff v e

def charge (t v : V) : ℤ :=
  (if G.input = v then 1 else 0) - (if t = v then 1 else 0)

def Sends (f : E → ℤ) (k : ℤ) : Prop :=
  ∀ v, G.div f v = k * G.charge G.output v

def Bounded (f : E → ℤ) : Prop := ∀ e, -1 ≤ f e ∧ f e ≤ 1

def IsCut (S : Finset V) : Prop := G.input ∈ S ∧ G.output ∉ S

def cut (S : Finset V) : Finset E :=
  univ.filter fun e => decide (G.a e ∈ S) ≠ decide (G.b e ∈ S)

theorem div_add (f g : E → ℤ) (v : V) :
    G.div (fun e => f e + g e) v = G.div f v + G.div g v := by
  simp [div, add_mul, sum_add_distrib]

theorem div_sub (f g : E → ℤ) (v : V) :
    G.div (fun e => f e - g e) v = G.div f v - G.div g v := by
  simp [div, sub_mul, sum_sub_distrib]

theorem sum_div (f : E → ℤ) (S : Finset V) :
    ∑ v ∈ S, G.div f v =
    ∑ e, f e * ((if G.a e ∈ S then 1 else 0) - (if G.b e ∈ S then 1 else 0)) := by
  unfold div
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp [← mul_sum, coeff, sum_sub_distrib, eq_comm]

omit [Fintype E] in
theorem sum_charge (S : Finset V) (t : V) :
    ∑ v ∈ S, G.charge t v =
      (if G.input ∈ S then 1 else 0) - (if t ∈ S then 1 else 0) := by
  simp [charge, sum_sub_distrib, eq_comm]

theorem flow_across {f : E → ℤ} {k : ℤ} (hf : G.Sends f k)
    {S : Finset V} (hs : G.IsCut S) :
    ∑ e, f e * ((if G.a e ∈ S then 1 else 0) - (if G.b e ∈ S then 1 else 0)) = k := by
  rw [← G.sum_div, sum_congr rfl (fun v _ => hf v), ← mul_sum, G.sum_charge]
  simp [hs.1, hs.2]

theorem cut_size (S : Finset V) :
    ((G.cut S).card : ℤ) =
      ∑ e, if decide (G.a e ∈ S) ≠ decide (G.b e ∈ S) then (1 : ℤ) else 0 := by
  rw [← sum_filter]
  simp [cut]

theorem flow_le_cut {f : E → ℤ} {k : ℤ} (hf : G.Sends f k) (hb : Bounded f)
    {S : Finset V} (hs : G.IsCut S) : k ≤ (G.cut S).card := by
  rw [← G.flow_across hf hs, G.cut_size]
  refine sum_le_sum fun e _ => ?_
  have := hb e
  by_cases ha : G.a e ∈ S <;> by_cases hc : G.b e ∈ S <;> simp [ha, hc] <;> omega

variable [Fintype V] [DecidableEq E]

/-- A region is accessible if one unit of flux can be sent to each
of its vertices separately while using only edges of that region. -/
private def Accessible (allow : E → ℤ → Prop) (s : Set V) : Prop :=
  ∀ y ∈ s, ∃ f : E → ℤ, (∀ e, allow e (f e)) ∧
    (∀ v, G.div f v = G.charge y v) ∧
    ∀ e, f e ≠ 0 → G.a e ∈ s ∧ G.b e ∈ s

private def CanReach (allow : E → ℤ → Prop) (y : V) : Prop :=
  ∃ s, y ∈ s ∧ G.Accessible allow s

omit [Fintype V] in
private theorem can_step {allow : E → ℤ → Prop} {x y : V} {e : E} {d : ℤ}
    (hx : G.CanReach allow x) (hd : allow e d)
    (heds : (G.a e = x ∧ G.b e = y ∧ d = 1) ∨ (G.b e = x ∧ G.a e = y ∧ d = -1)) :
    G.CanReach allow y := by
  obtain ⟨s, hxs, hs⟩ := hx
  by_cases hy : y ∈ s
  · exact ⟨s, hy, hs⟩
  refine ⟨insert y s, Set.mem_insert _ _, ?_⟩
  intro z hz
  rcases Set.mem_insert_iff.mp hz with rfl | hz
  · obtain ⟨f, hf, hdiv, hsu⟩ := hs x hxs
    have he : f e = 0 := by
      by_contra hn
      obtain ⟨ha, hb⟩ := hsu e hn
      rcases heds with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
      · exact hy hb
      · exact hy ha
    refine ⟨fun j => f j + if j = e then d else 0, ?_, ?_, ?_⟩
    · intro j
      by_cases hj : j = e
      · simpa [hj, he] using hd
      · simpa [hj] using hf j
    · intro v
      rw [G.div_add, hdiv]
      have hsingle : G.div (fun j => if j = e then d else 0) v = d * G.coeff v e := by
        simp [div, ite_mul]
      rw [hsingle]
      rcases heds with ⟨ha, hb, rfl⟩ | ⟨hb, ha, rfl⟩ <;>
        simp only [coeff, charge, ha, hb, one_mul, neg_mul] <;> omega
    · intro j hj
      by_cases h : j = e
      · subst j
        rcases heds with ⟨ha, hb, _⟩ | ⟨hb, ha, _⟩ <;> simp [ha, hb, hxs]
      · simp only [ite_eq_right h, add_zero] at hj
        exact ⟨Set.mem_insert_of_mem _ (hsu j hj).1, Set.mem_insert_of_mem _ (hsu j hj).2⟩
  · obtain ⟨f, hf, hdiv, hsu⟩ := hs z hz
    exact ⟨f, hf, hdiv, fun e he =>
      ⟨Set.mem_insert_of_mem _ (hsu e he).1, Set.mem_insert_of_mem _ (hsu e he).2⟩⟩

/-- Either a unit can be sent, or there is a cut through which no
allowed step goes from the input side to the output side. -/
theorem unit_or_cut (allow : E → ℤ → Prop) (hz : ∀ e, allow e 0) :
    (∃ f, (∀ e, allow e (f e)) ∧ G.Sends f 1) ∨
    (∃ S, G.IsCut S ∧
      (∀ e, G.a e ∈ S → G.b e ∉ S → ¬ allow e 1) ∧
      (∀ e, G.b e ∈ S → G.a e ∉ S → ¬ allow e (-1))) := by
  classical
  by_cases h : G.CanReach allow G.output
  · obtain ⟨s, ht, hs⟩ := h
    obtain ⟨f, hf, hv, _⟩ := hs _ ht
    exact .inl ⟨f, hf, fun v => by rw [hv, one_mul]⟩
  have hi : G.CanReach allow G.input := by
    refine ⟨{G.input}, Set.mem_singleton _, ?_⟩
    intro y hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact ⟨fun _ => 0, hz, by simp [div, charge], by simp⟩
  refine .inr ⟨univ.filter (G.CanReach allow), ?_, ?_, ?_⟩
  · simp [IsCut, hi, h]
  · intro e ha hb hp
    exact hb (mem_filter.mpr ⟨mem_univ _, G.can_step (mem_filter.mp ha).2 hp
      (.inl ⟨rfl, rfl, rfl⟩)⟩)
  · intro e hb ha hp
    exact ha (mem_filter.mpr ⟨mem_univ _, G.can_step (mem_filter.mp hb).2 hp
      (.inr ⟨rfl, rfl, rfl⟩)⟩)

omit [Fintype V] [DecidableEq E] in
theorem has_cut : ∃ n : ℕ, ∃ S, G.IsCut S ∧ (G.cut S).card = n :=
  ⟨_, {G.input}, by simp [IsCut, Ne.symm G.distinct], rfl⟩

/-- Minimum number of wires across an input-output cut. -/
def width : ℕ := by
  classical
  exact Nat.find G.has_cut

omit [DecidableEq E] in
theorem exists_optimal_cut : ∃ S, G.IsCut S ∧ (G.cut S).card = G.width := by
  classical
  exact Nat.find_spec G.has_cut

omit [DecidableEq E] in
theorem width_le {S : Finset V} (hs : G.IsCut S) : G.width ≤ (G.cut S).card := by
  classical
  exact Nat.find_min' G.has_cut ⟨S, hs, rfl⟩

/-- Augment integral flux until the minimum cut is saturated. -/
theorem flow_of_le_width (k : ℕ) (hk : k ≤ G.width) :
    ∃ f, Bounded f ∧ G.Sends f k := by
  induction k with
  | zero =>
    exact ⟨fun _ => 0, by simp [Bounded], by simp [Sends, div]⟩
  | succ k ih =>
    obtain ⟨f, hb, hf⟩ := ih (Nat.le_of_succ_le hk)
    let allow (e : E) (z : ℤ) := -1 ≤ f e + z ∧ f e + z ≤ 1
    rcases G.unit_or_cut allow (fun e => by simpa [allow] using hb e) with
      ⟨u, hu, hd⟩ | ⟨S, hs, hp, hm⟩
    · refine ⟨fun e => f e + u e, hu, fun v => ?_⟩
      rw [G.div_add, hd, hf, Nat.cast_succ, add_mul]
    · have heq : (k : ℤ) = (G.cut S).card := by
        rw [← G.flow_across hf hs, G.cut_size]
        refine sum_congr rfl fun e _ => ?_
        have := hb e
        by_cases ha : G.a e ∈ S <;> by_cases hc : G.b e ∈ S
        · simp [ha, hc]
        · have h := hp e ha hc
          unfold allow at h
          simp [ha, hc]
          omega
        · have h := hm e hc ha
          unfold allow at h
          simp [ha, hc]
          omega
        · simp [ha, hc]
      have := G.width_le hs
      omega

/-- A positive integral flow contains a unit subflow using only edges
of the original flow and respecting its signs. -/
private theorem unit_subflow {f : E → ℤ} (hb : Bounded f) {k : ℤ}
    (hf : G.Sends f k) (hk : 0 < k) :
    ∃ u, (∀ e, u e = 0 ∨ u e = f e) ∧ G.Sends u 1 := by
  rcases G.unit_or_cut (fun e z => z = 0 ∨ z = f e) (fun _ => Or.inl rfl) with
    h | ⟨S, hs, hp, hm⟩
  · exact h
  exfalso
  apply hk.not_ge
  rw [← G.flow_across hf hs]
  refine sum_nonpos fun e _ => ?_
  have := hb e
  by_cases ha : G.a e ∈ S <;> by_cases hc : G.b e ∈ S
  · simp [ha, hc]
  · have h := hp e ha hc
    simp [ha, hc]
    omega
  · have h := hm e hc ha
    simp [ha, hc]
    omega
  · simp [ha, hc]

/-- Each commodity transports one unit and a wire can be used by at
most one commodity. A separate colour can therefore travel on each. -/
structure Routing (k : ℕ) where
  flow : Fin k → E → ℤ
  sends : ∀ i, G.Sends (flow i) 1
  disjoint : ∀ i j e, flow i e ≠ 0 → flow j e ≠ 0 → i = j
  bound : ∀ i, Bounded (flow i)

theorem decompose (k : ℕ) (f : E → ℤ) (hb : Bounded f) (hf : G.Sends f k) :
    ∃ p : G.Routing k, ∀ i e, p.flow i e ≠ 0 → p.flow i e = f e := by
  induction k generalizing f with
  | zero =>
    exact ⟨⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
      fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨u, hu, hd⟩ := G.unit_subflow hb hf (by omega)
    let r (e : E) := f e - u e
    have hr : Bounded r := by
      intro e
      have := hb e
      have := hu e
      unfold r
      omega
    have hsend : G.Sends r k := by
      intro v
      unfold r
      rw [G.div_sub, hf, hd, Nat.cast_succ, add_mul, add_sub_cancel_right]
    obtain ⟨p, hp⟩ := ih r hr hsend
    let g : Fin (k+1) → E → ℤ := Fin.cons u p.flow
    have hdu (i : Fin k) (e : E) (h : p.flow i e ≠ 0) : u e = 0 := by
      have hr' := hp i e h
      unfold r at hr'
      have := hu e
      omega
    have heq (i : Fin (k+1)) (e : E) (h : g i e ≠ 0) : g i e = f e := by
      cases i using Fin.cases with
      | zero =>
        simp only [g, Fin.cons_zero] at h ⊢
        exact (hu e).resolve_left h
      | succ j =>
        simp only [g, Fin.cons_succ] at h ⊢
        simpa [r, hdu j e h] using hp j e h
    refine ⟨⟨g, ?_, ?_, ?_⟩, heq⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hd
      | succ j => exact p.sends j
    · intro i j e hi hj
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [g, Fin.cons_zero, Fin.cons_succ] at hi hj
      · rfl
      · exact (hi (hdu _ e hj)).elim
      · exact (hj (hdu _ e hi)).elim
      · exact congrArg Fin.succ (p.disjoint _ _ e hi hj)
    · intro i e
      by_cases h : g i e = 0
      · simp [h]
      · rw [heq _ _ h]
        exact hb e

theorem routing_exists : Nonempty (G.Routing G.width) := by
  obtain ⟨f, hb, hf⟩ := G.flow_of_le_width _ le_rfl
  obtain ⟨p, _⟩ := G.decompose _ _ hb hf
  exact ⟨p⟩

end Wiring
end Monitored
