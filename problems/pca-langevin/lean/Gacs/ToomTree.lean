import Mathlib

/-!
# Three terminals in a graph of clusters and forks

Abstract combinatorics behind the Spanning Lemma of Gács, *A new version of Toom's proof*
(arXiv:2105.05968, Lemma "Spanning"). The points of a type `α` are partitioned into *clusters*
(the classes of a setoid) and a symmetric relation `Fk` ("fork") links points of possibly
different clusters. If three points `u₁, u₂, u₃` are connected by cluster-equivalences and
forks, then (`exists_Y`) there are

* a *centre* cluster with three points `c₁ ≈ c₂ ≈ c₃` in it, and
* three *legs*: `Leg Fk c_j l_j u_j` says that `l_j = [(a₁, b₁), …, (a_m, b_m)]` is a chain
  `c_j —Fk— a₁ ≈ b₁ —Fk— a₂ ≈ b₂ ⋯ a_m ≈ b_m = u_j` leading from the centre to the terminal,

such that the centre and all clusters of all legs are pairwise distinct. This is the minimal
tree connecting three terminals in the graph of clusters, in the only two shapes it can have
(the paper: "a point connected via disjoint paths to the poles or a triangle connected via
disjoint paths to these poles").
-/

namespace Gacs

namespace Toom

section YTree

variable {α : Type*} [s : Setoid α] (Fk : α → α → Prop)

/-- The cluster of the first point of a pair. -/
def cl (p : α × α) : Quotient s := Quotient.mk s p.1

/-- `Seg Fk x [(a₁,b₁),…,(a_m,b_m)] y`: `x —Fk— a₁ ≈ b₁ —Fk— a₂ ≈ b₂ ⋯ b_m —Fk— y`. -/
def Seg : α → List (α × α) → α → Prop
  | x, [], y => Fk x y
  | x, p :: l, y => Fk x p.1 ∧ p.1 ≈ p.2 ∧ Seg p.2 l y

/-- `Leg Fk c [(a₁,b₁),…,(a_m,b_m)] u`: `c —Fk— a₁ ≈ b₁ —Fk— a₂ ≈ b₂ ⋯ a_m ≈ b_m = u`
(and `c = u` for the empty list). -/
def Leg : α → List (α × α) → α → Prop
  | c, [], u => c = u
  | c, p :: l, u => Fk c p.1 ∧ p.1 ≈ p.2 ∧ Leg p.2 l u

variable {Fk}

theorem seg_append {x y : α} {l₁ l₂ : List (α × α)} {p : α × α} :
    Seg Fk x (l₁ ++ p :: l₂) y ↔ Seg Fk x l₁ p.1 ∧ p.1 ≈ p.2 ∧ Seg Fk p.2 l₂ y := by
  induction l₁ generalizing x with
  | nil => simp [Seg]
  | cons q l₁ ih => simp [Seg, ih, and_assoc]

theorem leg_append {c u : α} {l₁ l₂ : List (α × α)} {p : α × α} :
    Leg Fk c (l₁ ++ p :: l₂) u ↔ Seg Fk c l₁ p.1 ∧ p.1 ≈ p.2 ∧ Leg Fk p.2 l₂ u := by
  induction l₁ generalizing c with
  | nil => simp [Seg, Leg]
  | cons q l₁ ih => simp [Seg, Leg, ih, and_assoc]

theorem seg_all {x y : α} {l : List (α × α)} (h : Seg Fk x l y) : ∀ p ∈ l, p.1 ≈ p.2 := by
  induction l generalizing x with
  | nil => simp
  | cons q l ih =>
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h.2.1
    · exact ih h.2.2 p hp

theorem leg_all {c u : α} {l : List (α × α)} (h : Leg Fk c l u) : ∀ p ∈ l, p.1 ≈ p.2 := by
  induction l generalizing c with
  | nil => simp
  | cons q l ih =>
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h.2.1
    · exact ih h.2.2 p hp

theorem seg_reverse (hFk : Symmetric Fk) {x y : α} {l : List (α × α)} (h : Seg Fk x l y) :
    Seg Fk y (l.reverse.map Prod.swap) x := by
  induction l generalizing x with
  | nil => exact hFk h
  | cons p l ih =>
    obtain ⟨h1, h2, h3⟩ := h
    rw [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, seg_append]
    exact ⟨ih h3, Setoid.symm h2, hFk h1⟩

theorem map_cl_reverse_swap {l : List (α × α)} (h : ∀ p ∈ l, p.1 ≈ p.2) :
    (l.reverse.map Prod.swap).map cl = (l.map cl).reverse := by
  rw [List.map_map, ← List.map_reverse]
  refine List.map_congr_left fun p hp => ?_
  exact Quotient.sound (Setoid.symm (h p (List.mem_reverse.1 hp)))

/-- Cutting a leg at a cluster met again: if `x` lies in the cluster of some pair of the leg,
the part of the leg after the last such pair is a path from `x` with distinct clusters. -/
theorem leg_cut {l : List (α × α)} {c u : α} (hl : Leg Fk c l u) (hd : (l.map cl).Nodup) {x : α}
    (hx : ∃ p ∈ l, x ≈ p.1) :
    ∃ b l', x ≈ b ∧ Leg Fk b l' u ∧ (Quotient.mk s x :: l'.map cl).Nodup := by
  induction l generalizing c with
  | nil => simp at hx
  | cons p t ih =>
    obtain ⟨-, h2, h3⟩ := hl
    rw [List.map_cons, List.nodup_cons] at hd
    by_cases ht : ∃ q ∈ t, x ≈ q.1
    · exact ih h3 hd.2 ht
    · obtain ⟨q, hq, hxq⟩ := hx
      have hqp : q = p := by
        rcases List.mem_cons.1 hq with h | h
        · exact h
        · exact absurd ⟨q, h, hxq⟩ ht
      subst hqp
      refine ⟨q.2, t, Setoid.trans hxq h2, h3, ?_⟩
      rw [List.nodup_cons]
      refine ⟨?_, hd.2⟩
      intro hmem
      obtain ⟨r, hr, hre⟩ := List.mem_map.1 hmem
      exact ht ⟨r, hr, Quotient.exact hre.symm⟩

/-- Two connected points are joined by a path through pairwise distinct clusters. -/
theorem exists_path {x y : α} (h : Relation.ReflTransGen (fun a b => a ≈ b ∨ Fk a b) x y) :
    ∃ b l, x ≈ b ∧ Leg Fk b l y ∧ (Quotient.mk s x :: l.map cl).Nodup := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨y, [], Setoid.refl y, rfl, by simp⟩
  | @head a c hstep _ ih =>
    obtain ⟨b, l, hb, hl, hd⟩ := ih
    rcases hstep with hC | hF
    · refine ⟨b, l, Setoid.trans hC hb, hl, ?_⟩
      have : Quotient.mk s a = Quotient.mk s c := Quotient.sound hC
      rw [this]
      exact hd
    · have hleg : Leg Fk a ((c, b) :: l) y := ⟨hF, hb, hl⟩
      have hd' : (((c, b) :: l).map cl).Nodup := hd
      by_cases hx : ∃ p ∈ (c, b) :: l, a ≈ p.1
      · exact leg_cut hleg hd' hx
      · refine ⟨a, (c, b) :: l, Setoid.refl a, hleg, ?_⟩
        rw [List.nodup_cons]
        refine ⟨?_, hd'⟩
        intro hmem
        obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hmem
        exact hx ⟨p, hp, Quotient.exact hpe.symm⟩

/-- Splitting a path `x ≈ b`, `Leg b l y` at one of its pairs. -/
theorem path_split (hFk : Symmetric Fk) {x b y : α} {l l₁ l₂ : List (α × α)} {q : α × α}
    (hb : x ≈ b) (hl : Leg Fk b l y) (e : (x, b) :: l = l₁ ++ q :: l₂) :
    q.1 ≈ q.2 ∧ Leg Fk q.2 l₂ y ∧ Leg Fk q.1 (l₁.reverse.map Prod.swap) x ∧
      ∀ p ∈ l₁, p.1 ≈ p.2 := by
  cases l₁ with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨hb, hl, rfl, by simp⟩
  | cons r l₁ =>
    simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨h1, h2, h3⟩ := leg_append.1 hl
    refine ⟨h2, h3, ?_, ?_⟩
    · rw [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, leg_append]
      exact ⟨seg_reverse hFk h1, Setoid.symm hb, rfl⟩
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hb
      · exact seg_all h1 p hp

end YTree

theorem exists_last {β : Type*} (P : β → Prop) :
    ∀ l : List β, (∃ p ∈ l, P p) → ∃ l₁ p l₂, l = l₁ ++ p :: l₂ ∧ P p ∧ ∀ q ∈ l₂, ¬P q := by
  intro l
  induction l with
  | nil => simp
  | cons h t ih =>
    intro hex
    by_cases ht : ∃ p ∈ t, P p
    · obtain ⟨l₁, p, l₂, rfl, hp, hq⟩ := ih ht
      exact ⟨h :: l₁, p, l₂, rfl, hp, hq⟩
    · obtain ⟨p, hp, hPp⟩ := hex
      have : p = h := by
        rcases List.mem_cons.1 hp with e | e
        · exact e
        · exact absurd ⟨p, e, hPp⟩ ht
      subst this
      exact ⟨[], p, t, rfl, hPp, fun q hq hPq => ht ⟨q, hq, hPq⟩⟩

theorem nodup_Y {β : Type*} {A B C : List β} {a : β} (h1 : (A ++ a :: B).Nodup) (h2 : C.Nodup)
    (h3 : ∀ z ∈ C, z ∉ A ++ a :: B) : (a :: (A.reverse ++ B ++ C)).Nodup := by
  simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons,
    List.mem_reverse, List.nodup_reverse] at h1 h3 ⊢
  obtain ⟨hA, ⟨haB, hB⟩, hAB⟩ := h1
  refine ⟨?_, ⟨hA, hB, ?_⟩, h2, ?_⟩
  · rintro ((h | h) | h)
    · exact hAB a h a (Or.inl rfl) rfl
    · exact haB h
    · exact h3 a h (Or.inr (Or.inl rfl))
  · intro x hx y hy hxy
    exact hAB x hx y (Or.inr hy) hxy
  · intro x hx y hy hxy
    subst hxy
    rcases hx with hx | hx
    · exact h3 x hy (Or.inl hx)
    · exact h3 x hy (Or.inr (Or.inr hx))

section YTree

variable {α : Type*} [s : Setoid α] {Fk : α → α → Prop}

/-- **Three connected terminals span a tripod of distinct clusters.** -/
theorem exists_Y (hFk : Symmetric Fk) {u₁ u₂ u₃ : α}
    (h₂ : Relation.ReflTransGen (fun a b => a ≈ b ∨ Fk a b) u₁ u₂)
    (h₃ : Relation.ReflTransGen (fun a b => a ≈ b ∨ Fk a b) u₁ u₃) :
    ∃ (c₁ c₂ c₃ : α) (l₁ l₂ l₃ : List (α × α)), c₁ ≈ c₂ ∧ c₁ ≈ c₃ ∧
      Leg Fk c₁ l₁ u₁ ∧ Leg Fk c₂ l₂ u₂ ∧ Leg Fk c₃ l₃ u₃ ∧
      (Quotient.mk s c₁ :: (l₁.map cl ++ l₂.map cl ++ l₃.map cl)).Nodup := by
  obtain ⟨b, l, hb, hl, hd⟩ := exists_path h₂
  obtain ⟨b', l', hb', hl', hd'⟩ := exists_path h₃
  have hd1 : (((u₁, b) :: l).map cl).Nodup := hd
  have hd1' : (((u₁, b') :: l').map cl).Nodup := hd'
  obtain ⟨m₁', q, m₂', e', ⟨p, hp, hpq⟩, hlast⟩ :=
    exists_last (fun q : α × α => ∃ p ∈ (u₁, b) :: l, p.1 ≈ q.1) ((u₁, b') :: l')
      ⟨(u₁, b'), List.mem_cons_self, (u₁, b), List.mem_cons_self, Setoid.refl _⟩
  obtain ⟨m₁, m₂, e⟩ := List.append_of_mem hp
  obtain ⟨hp12, hleg2, hleg1, hall⟩ := path_split hFk hb hl e
  obtain ⟨hq12, hleg3, -, -⟩ := path_split hFk hb' hl' e'
  refine ⟨p.1, p.2, q.2, m₁.reverse.map Prod.swap, m₂, m₂', hp12,
    Setoid.trans hpq hq12, hleg1, hleg2, hleg3, ?_⟩
  rw [map_cl_reverse_swap hall]
  rw [e, List.map_append, List.map_cons] at hd1
  rw [e', List.map_append, List.map_cons] at hd1'
  refine nodup_Y hd1 ((List.nodup_cons.1 (List.nodup_append.1 hd1').2.1).2) ?_
  intro z hz hz'
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hz
  have hz'' : cl r ∈ ((u₁, b) :: l).map cl := by
    rw [e, List.map_append, List.map_cons]
    exact hz'
  obtain ⟨p', hp', hpe⟩ := List.mem_map.1 hz''
  exact hlast r hr ⟨p', hp', Quotient.exact hpe⟩

end YTree

end Toom

end Gacs
