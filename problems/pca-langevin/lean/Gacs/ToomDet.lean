import Gacs.ToomWalk
import Gacs.ToomTree

/-!
# The deterministic half of Toom's theorem: small explanations

Setting. `W` is a set of space-time points ("wrong" updates), `N` a set of points ("noise":
violated updates) and `E 0, E 1, E 2 : Pt → Pt` are *excuse* maps: for every wrong point `v`
that is not noise, `E j v` is a wrong input of `v` (one time step earlier) on which the
functional `L j` is as large as it can be on the inputs of `v`: `L 0 = -x`, `L 1 = -y`,
`L 2 = x + y`, so `L j (E j v) = L j v` for `j = 0, 1` and `L 2 (E 2 v) = L 2 v + 1`
(`Excuse`). For NEC majority such maps exist because a wrong update that is not violated has at
least two wrong inputs (`excuse_spec`).

Main result (`exists_noise_set`): every wrong point `r` has, for some `n ≥ 1`, a set of `n`
distinct noise points in `Cand n r`, i.e. lying on a walk of `8 (n - 1)` steps from `r`.

The proof follows Gács, *A new version of Toom's proof* (arXiv:2105.05968), Section 3, in two
space dimensions, with these changes of presentation.

* *Arrows* go from a wrong non-noise point to its three excuses. Two points of the same time
  `t` are in the same *cluster* (`Clu`) if they are joined by a path of arrows, traversed in
  either direction, through points of time `≤ t`. Clusters are taken in the whole arrow graph,
  not in the part reachable from the root.
* Instead of trees with unprocessed nodes, the statement proved by induction on time is
  `Expl v` for three points `v 0, v 1, v 2` (the *poles*) of one cluster: there are `f + 1`
  distinct noise points connected to the cluster through earlier times, a number `R` of
  refinements with `∑ j, L j (v j) + R ≤ f`, and a connected system (`Web`) of `f + 3 R` edges
  containing the poles and the noise points. `f` is the number of forks and `3 R` bounds the
  number of arrows of the explanation tree of the paper.
* The Spanning Lemma is used in the form `exists_Y` (three terminals span a centre cluster and
  three legs of distinct clusters); the telescoping sum of the paper is `leg_expl`.
-/

namespace Gacs

namespace Toom

/-! ## Geometry -/

/-- The three functionals `L₁ = -x`, `L₂ = -y`, `L₃ = x + y` (indexed by `0, 1, 2`). -/
def L (j : Fin 3) (p : Pt) : ℤ :=
  if j = 0 then -p.2.1 else if j = 1 then -p.2.2 else p.2.1 + p.2.2

theorem sum_L (p : Pt) : ∑ j, L j p = 0 := by
  simp only [Fin.sum_univ_three, L]
  simp only [ite_true, Fin.reduceEq, ite_false]
  ring

/-- `w` is one of the three inputs of `v`. -/
def IsInput (v w : Pt) : Prop :=
  w.1 + 1 = v.1 ∧ ((w.2.1 = v.2.1 ∧ w.2.2 = v.2.2) ∨ (w.2.1 = v.2.1 ∧ w.2.2 = v.2.2 + 1) ∨
    (w.2.1 = v.2.1 + 1 ∧ w.2.2 = v.2.2))

/-- `a` and `b` have the same time and are equal or differ by one of the six fork vectors
`±(0,1)`, `±(1,0)`, `±(1,-1)`. -/
def ForkR (a b : Pt) : Prop :=
  a.1 = b.1 ∧ b.2.1 - a.2.1 ≤ 1 ∧ a.2.1 - b.2.1 ≤ 1 ∧ b.2.2 - a.2.2 ≤ 1 ∧ a.2.2 - b.2.2 ≤ 1 ∧
    (b.2.1 + b.2.2) - (a.2.1 + a.2.2) ≤ 1 ∧ (a.2.1 + a.2.2) - (b.2.1 + b.2.2) ≤ 1

theorem forkR_symm {a b : Pt} (h : ForkR a b) : ForkR b a := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h0.symm, h2, h1, h4, h3, h6, h5⟩

theorem forkR_of_inputs {v a b : Pt} (ha : IsInput v a) (hb : IsInput v b) : ForkR a b := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  unfold ForkR
  omega

/-- Along a fork each functional changes by at most one. -/
theorem forkR_L {a b : Pt} (h : ForkR a b) (j : Fin 3) : L j b - L j a ≤ 1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  unfold L
  split_ifs <;> omega

theorem forkR_nbrs {a b : Pt} (h : ForkR a b) : b ∈ nbrs a := by
  obtain ⟨t, x, y⟩ := a
  obtain ⟨t', x', y'⟩ := b
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  simp only at h0 h1 h2 h3 h4 h5 h6
  have hx : x' = x ∨ x' = x + 1 ∨ x' = x - 1 := by omega
  have hy : y' = y ∨ y' = y + 1 ∨ y' = y - 1 := by omega
  subst h0
  rw [mem_nbrs]
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first
    | (exfalso; omega)
    | simp

theorem input_nbrs {v w : Pt} (h : IsInput v w) : w ∈ nbrs v ∧ v ∈ nbrs w := by
  obtain ⟨t, x, y⟩ := v
  obtain ⟨t', x', y'⟩ := w
  obtain ⟨h0, h⟩ := h
  simp only at h0 h
  subst h0
  rw [mem_nbrs, mem_nbrs]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-! ## Excuses, arrows, clusters -/

/-- The excuse maps: for a wrong point `v` that is not noise, `E j v` is a wrong input of `v`
on which `L j` takes its maximum over the inputs of `v`. -/
structure Excuse (W N : Set Pt) (E : Fin 3 → Pt → Pt) : Prop where
  mem : ∀ v ∈ W, v ∉ N → ∀ j, E j v ∈ W
  input : ∀ v ∈ W, v ∉ N → ∀ j, IsInput v (E j v)
  gain0 : ∀ v ∈ W, v ∉ N → L 0 (E 0 v) = L 0 v
  gain1 : ∀ v ∈ W, v ∉ N → L 1 (E 1 v) = L 1 v
  gain2 : ∀ v ∈ W, v ∉ N → L 2 (E 2 v) = L 2 v + 1

/-- An arrow leads from a wrong point that is not noise to each of its three excuses. -/
def Arrow (W N : Set Pt) (E : Fin 3 → Pt → Pt) (p q : Pt) : Prop :=
  p ∈ W ∧ p ∉ N ∧ ∃ j, q = E j p

/-- `p` and `q` are joined by a path of arrows, in either direction, through points of time
`≤ t`. -/
def ConnLE (W N : Set Pt) (E : Fin 3 → Pt → Pt) (t : ℕ) : Pt → Pt → Prop :=
  Relation.ReflTransGen fun p q => (Arrow W N E p q ∨ Arrow W N E q p) ∧ p.1 ≤ t ∧ q.1 ≤ t

/-- Two points are in the same cluster: same time `t`, joined through times `≤ t`. -/
def Clu (W N : Set Pt) (E : Fin 3 → Pt → Pt) (p q : Pt) : Prop :=
  p.1 = q.1 ∧ ConnLE W N E p.1 p q

variable {W N : Set Pt} {E : Fin 3 → Pt → Pt}

theorem arrow_time (hE : Excuse W N E) {p q : Pt} (h : Arrow W N E p q) : q.1 + 1 = p.1 := by
  obtain ⟨hW, hN, j, rfl⟩ := h
  exact (hE.input p hW hN j).1

theorem arrow_mem (hE : Excuse W N E) {p q : Pt} (h : Arrow W N E p q) : q ∈ W := by
  obtain ⟨hW, hN, j, rfl⟩ := h
  exact hE.mem p hW hN j

theorem connLE_refl (t : ℕ) (p : Pt) : ConnLE W N E t p p := Relation.ReflTransGen.refl

theorem connLE_symm {t : ℕ} {p q : Pt} (h : ConnLE W N E t p q) : ConnLE W N E t q p := by
  have hsymm : Std.Symm fun p q : Pt =>
      (Arrow W N E p q ∨ Arrow W N E q p) ∧ p.1 ≤ t ∧ q.1 ≤ t := by
    refine ⟨?_⟩
    rintro a b ⟨hab, ha, hb⟩
    exact ⟨hab.symm, hb, ha⟩
  exact Relation.ReflTransGen.stdSymm.symm _ _ h

theorem connLE_trans {t : ℕ} {p q r : Pt} (h : ConnLE W N E t p q) (h' : ConnLE W N E t q r) :
    ConnLE W N E t p r := Relation.ReflTransGen.trans h h'

theorem connLE_mono {t t' : ℕ} (htt : t ≤ t') {p q : Pt} (h : ConnLE W N E t p q) :
    ConnLE W N E t' p q :=
  Relation.ReflTransGen.mono (fun _ _ ⟨hab, ha, hb⟩ => ⟨hab, ha.trans htt, hb.trans htt⟩) _ _ h

theorem connLE_mem (hE : Excuse W N E) {t : ℕ} {p q : Pt} (h : ConnLE W N E t p q) (hp : p ∈ W) :
    q ∈ W := by
  induction h with
  | refl => exact hp
  | tail _ hbc _ =>
    rcases hbc.1 with ha | ha
    · exact arrow_mem hE ha
    · exact ha.1

/-- Noise points and points that are not wrong are alone in their cluster. -/
theorem connLE_eq_of_isolated (hE : Excuse W N E) {t : ℕ} {p q : Pt} (hp : p ∉ W ∨ p ∈ N)
    (ht : p.1 = t) (h : ConnLE W N E t p q) : q = p := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨c, ⟨hstep, h1, h2⟩, -⟩
  · rfl
  · rcases hstep with ha | ha
    · rcases hp with hp | hp
      · exact absurd ha.1 hp
      · exact absurd hp ha.2.1
    · have := arrow_time hE ha
      omega

theorem clu_refl (p : Pt) : Clu W N E p p := ⟨rfl, connLE_refl _ _⟩

theorem clu_symm {p q : Pt} (h : Clu W N E p q) : Clu W N E q p :=
  ⟨h.1.symm, by rw [← h.1]; exact connLE_symm h.2⟩

theorem clu_trans {p q r : Pt} (h : Clu W N E p q) (h' : Clu W N E q r) : Clu W N E p r :=
  ⟨h.1.trans h'.1, connLE_trans h.2 (by rw [h.1]; exact h'.2)⟩

/-- The partition of space-time into clusters. -/
def cluSetoid (W N : Set Pt) (E : Fin 3 → Pt → Pt) : Setoid Pt where
  r := Clu W N E
  iseqv := ⟨clu_refl, clu_symm, clu_trans⟩

/-! ## The cause graph of a cluster is connected -/

/-- `p` is a wrong point one step below `a`, joined to `a` through times `≤` the time of `a`:
a point of a cluster in the cause graph of the cluster of `a`. -/
structure Good (W N : Set Pt) (E : Fin 3 → Pt → Pt) (a p : Pt) : Prop where
  mem : p ∈ W
  time : p.1 + 1 = a.1
  conn : ConnLE W N E a.1 a p

/-- A fork between two good points. -/
def GFork (W N : Set Pt) (E : Fin 3 → Pt → Pt) (a p q : Pt) : Prop :=
  Good W N E a p ∧ Good W N E a q ∧ ForkR p q

/-- Connection through clusters and forks one step below `a`. -/
abbrev Conn (W N : Set Pt) (E : Fin 3 → Pt → Pt) (a : Pt) : Pt → Pt → Prop :=
  Relation.ReflTransGen fun p q => Clu W N E p q ∨ GFork W N E a p q

theorem gfork_symm {a : Pt} : Symmetric (GFork W N E a) :=
  fun _ _ h => ⟨h.2.1, h.1, forkR_symm h.2.2⟩

theorem good_excuse (hE : Excuse W N E) {a z : Pt} (haz : ConnLE W N E a.1 a z) (hzW : z ∈ W)
    (hzN : z ∉ N) (hzt : z.1 = a.1) (k : Fin 3) : Good W N E a (E k z) := by
  have h1 := (hE.input z hzW hzN k).1
  exact ⟨hE.mem z hzW hzN k, by omega,
    Relation.ReflTransGen.tail haz ⟨Or.inl ⟨hzW, hzN, k, rfl⟩, by omega, by omega⟩⟩

theorem fork_excuse (hE : Excuse W N E) {z : Pt} (hzW : z ∈ W) (hzN : z ∉ N) (j k : Fin 3) :
    ForkR (E j z) (E k z) :=
  forkR_of_inputs (hE.input z hzW hzN j) (hE.input z hzW hzN k)

theorem good_of_clu (hE : Excuse W N E) {a p q : Pt} (hp : Good W N E a p)
    (h : Clu W N E p q) : Good W N E a q :=
  ⟨connLE_mem hE h.2 hp.mem, by have := hp.time; have := h.1; omega,
    connLE_trans hp.conn (connLE_mono (by have := hp.time; omega) h.2)⟩

/-- **Connectedness of the cause graph** (the paper's Lemma `l.connSlice`). If `z` is joined to
the wrong non-noise point `a` through times `≤` the time of `a`, then: if `z` has the time of
`a`, all excuses of `a` and of `z` are connected through clusters and forks one step below;
if `z` is earlier, it is joined through earlier times to a point one step below `a` that is so
connected to the excuses of `a`. -/
theorem cause (hE : Excuse W N E) {a : Pt} (haW : a ∈ W) (haN : a ∉ N) {z : Pt}
    (hz : ConnLE W N E a.1 a z) :
    z ∈ W ∧ (z.1 = a.1 → z ∉ N ∧ ∀ j k, Conn W N E a (E j a) (E k z)) ∧
      (z.1 < a.1 → ∃ z₀, z₀.1 + 1 = a.1 ∧ Conn W N E a (E 0 a) z₀ ∧
        ConnLE W N E z₀.1 z₀ z) := by
  have hga : ∀ j, Good W N E a (E j a) := fun j =>
    good_excuse hE (connLE_refl _ _) haW haN rfl j
  induction hz with
  | refl =>
    refine ⟨haW, fun _ => ⟨haN, fun j k => ?_⟩, fun h => absurd h (lt_irrefl _)⟩
    exact .single (Or.inr ⟨hga j, hga k, fork_excuse hE haW haN j k⟩)
  | @tail b c hab hbc ih =>
    obtain ⟨hbW, ih1, ih2⟩ := ih
    obtain ⟨hstep, hb, hc⟩ := hbc
    rcases hstep with har | har
    · have ht := arrow_time hE har
      refine ⟨arrow_mem hE har, fun h => by omega, fun h => ?_⟩
      by_cases hbt : b.1 = a.1
      · obtain ⟨j, hj⟩ := har.2.2
        refine ⟨c, by omega, ?_, connLE_refl _ _⟩
        rw [hj]
        exact (ih1 hbt).2 0 j
      · obtain ⟨z₀, hz₀, hc₀, hl₀⟩ := ih2 (by omega)
        exact ⟨z₀, hz₀, hc₀,
          Relation.ReflTransGen.tail hl₀ ⟨Or.inl har, by omega, by omega⟩⟩
    · have ht := arrow_time hE har
      have har' := har
      obtain ⟨hcW, hcN, i, hbi⟩ := har
      refine ⟨hcW, fun h => ⟨hcN, fun j k => ?_⟩, fun h => ?_⟩
      · obtain ⟨z₀, hz₀, hc₀, hl₀⟩ := ih2 (by omega)
        have hclu : Clu W N E z₀ b := ⟨by omega, hl₀⟩
        have hgc : ∀ k, Good W N E a (E k c) := fun k =>
          good_excuse hE (Relation.ReflTransGen.tail hab ⟨Or.inr har', hb, hc⟩) hcW hcN h k
        have s1 : Conn W N E a (E j a) (E 0 a) :=
          .single (Or.inr ⟨hga j, hga 0, fork_excuse hE haW haN j 0⟩)
        have s2 : Conn W N E a z₀ (E i c) := by
          rw [← hbi]
          exact .single (Or.inl hclu)
        have s3 : Conn W N E a (E i c) (E k c) :=
          .single (Or.inr ⟨hgc i, hgc k, fork_excuse hE hcW hcN i k⟩)
        exact (s1.trans hc₀).trans (s2.trans s3)
      · obtain ⟨z₀, hz₀, hc₀, hl₀⟩ := ih2 (by omega)
        exact ⟨z₀, hz₀, hc₀,
          Relation.ReflTransGen.tail hl₀ ⟨Or.inr har', by omega, by omega⟩⟩

/-! ## Labels: which cluster of the cause graph a noise point lies under -/

/-- `x` lies under the cluster `q` of the cause graph of `a`: it is joined, through times at
most that of the cluster, to a good point of the cluster. -/
def HasLab (W N : Set Pt) (E : Fin 3 → Pt → Pt) (a x : Pt) (q : Quotient (cluSetoid W N E)) :
    Prop :=
  ∃ p, Quotient.mk (cluSetoid W N E) p = q ∧ Good W N E a p ∧ ConnLE W N E p.1 p x

/-- A point lies under at most one cluster of a given time. -/
theorem HasLab.unique {a x : Pt} {q q' : Quotient (cluSetoid W N E)} (h : HasLab W N E a x q)
    (h' : HasLab W N E a x q') : q = q' := by
  obtain ⟨p, rfl, hg, hc⟩ := h
  obtain ⟨p', rfl, hg', hc'⟩ := h'
  have e : p.1 = p'.1 := by
    have := hg.time
    have := hg'.time
    omega
  refine Quotient.sound (?_ : Clu W N E p p')
  exact ⟨e, connLE_trans hc (by rw [e]; exact connLE_symm hc')⟩

theorem HasLab.conn {a x : Pt} {q : Quotient (cluSetoid W N E)} (h : HasLab W N E a x q) :
    ConnLE W N E a.1 a x := by
  obtain ⟨p, -, hg, hc⟩ := h
  exact connLE_trans hg.conn (connLE_mono (by have := hg.time; omega) hc)

/-- Sets of points lying under disjoint families of clusters are disjoint. -/
theorem card_union_lab {A B : Finset Pt} {la lb : List (Quotient (cluSetoid W N E))} {a : Pt}
    (hA : ∀ x ∈ A, ∃ q ∈ la, HasLab W N E a x q) (hB : ∀ x ∈ B, ∃ q ∈ lb, HasLab W N E a x q)
    (hnd : (la ++ lb).Nodup) :
    (A ∪ B).card = A.card + B.card ∧ ∀ x ∈ A ∪ B, ∃ q ∈ la ++ lb, HasLab W N E a x q := by
  constructor
  · apply Finset.card_union_of_disjoint
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨q, hq, hl⟩ := hA x hxA
    obtain ⟨q', hq', hl'⟩ := hB x hxB
    exact (List.nodup_append.1 hnd).2.2 q hq q' hq' (hl.unique hl')
  · intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · obtain ⟨q, hq, hl⟩ := hA x h
      exact ⟨q, List.mem_append_left _ hq, hl⟩
    · obtain ⟨q, hq, hl⟩ := hB x h
      exact ⟨q, List.mem_append_right _ hq, hl⟩

/-! ## Explanations -/

theorem Web.of_eq {S : Set Pt} {ℓ ℓ' : ℕ} (h : Web S ℓ) (e : ℓ = ℓ') : Web S ℓ' := e ▸ h

/-- **Explanation of a spanned cluster.** For three points `v 0, v 1, v 2` of one cluster:
a set `F` of `f + 1` noise points joined to the cluster through times at most its own, and a
web of `f + 3 R` edges containing the three points and `F`, where
`∑ j, L j (v j) + R ≤ f` (`∑ j, L j (v j)` is the *span*). -/
def Expl (W N : Set Pt) (E : Fin 3 → Pt → Pt) (v : Fin 3 → Pt) : Prop :=
  ∃ (F : Finset Pt) (f R : ℕ) (S : Set Pt),
    (∀ x ∈ F, x ∈ N ∧ ConnLE W N E (v 0).1 (v 0) x) ∧ F.card = f + 1 ∧
    (∑ j, L j (v j)) + (R : ℤ) ≤ (f : ℤ) ∧ Web S (f + 3 * R) ∧ (∀ j, v j ∈ S) ∧ ∀ x ∈ F, x ∈ S

theorem leg_good_start {a c u : Pt} {l : List (Pt × Pt)}
    (hl : Leg (s := cluSetoid W N E) (GFork W N E a) c l u) (hu : Good W N E a u) :
    Good W N E a c := by
  cases l with
  | nil =>
    have : c = u := hl
    rw [this]
    exact hu
  | cons p l => exact hl.1.1

/-- **Explanation of a leg** (the telescoping sum in the proof of the Spanning Lemma). Along a
leg from `c` to `u` through distinct clusters, in the direction of the functional `L j`: if
every spanned cluster one step below `a₀` has an explanation, then there are `f` noise points
under the clusters of the leg and a web of `f + 3 R` edges containing `c`, `u` and these noise
points, with `L j u - L j c + R ≤ f`. -/
theorem leg_expl (hE : Excuse W N E) {a₀ : Pt}
    (IH : ∀ v : Fin 3 → Pt, v 0 ∈ W → (v 0).1 + 1 = a₀.1 → (∀ j, Clu W N E (v 0) (v j)) →
      Expl W N E v)
    (j : Fin 3) (l : List (Pt × Pt)) :
    ∀ c u : Pt, Good W N E a₀ c → Leg (s := cluSetoid W N E) (GFork W N E a₀) c l u →
      (l.map (cl (s := cluSetoid W N E))).Nodup →
      ∃ (F : Finset Pt) (f R : ℕ) (S : Set Pt),
        (∀ x ∈ F, x ∈ N) ∧
        (∀ x ∈ F, ∃ q ∈ l.map (cl (s := cluSetoid W N E)), HasLab W N E a₀ x q) ∧
        F.card = f ∧ L j u - L j c + (R : ℤ) ≤ (f : ℤ) ∧ Web S (f + 3 * R) ∧ c ∈ S ∧ u ∈ S ∧
        ∀ x ∈ F, x ∈ S := by
  induction l with
  | nil =>
    intro c u _ hl _
    have : c = u := hl
    subst this
    exact ⟨∅, 0, 0, {c}, by simp, by simp, rfl, by simp, Web.single c, rfl, rfl, by simp⟩
  | cons p l ih =>
    intro c u hc hl hd
    obtain ⟨⟨-, hgp, hfork⟩, hC, hrest⟩ := hl
    have hC' : Clu W N E p.1 p.2 := hC
    have hgp2 : Good W N E a₀ p.2 := good_of_clu hE hgp hC'
    rw [List.map_cons, List.nodup_cons] at hd
    -- the poles of the cluster of `p`: `p.2` in direction `j`, `p.1` in the other two
    let v : Fin 3 → Pt := fun i => if i = j then p.2 else p.1
    have hv : ∀ i, v i = p.1 ∨ v i = p.2 := by
      intro i
      by_cases h : i = j
      · exact Or.inr (ite_eq_left h)
      · exact Or.inl (ite_eq_right h)
    have hclu : ∀ x y : Pt, (x = p.1 ∨ x = p.2) → (y = p.1 ∨ y = p.2) → Clu W N E x y := by
      rintro x y (rfl | rfl) (rfl | rfl)
      · exact clu_refl _
      · exact hC'
      · exact clu_symm hC'
      · exact clu_refl _
    have hv0W : v 0 ∈ W := by
      rcases hv 0 with h | h <;> rw [h]
      · exact hgp.mem
      · exact hgp2.mem
    have hv0t : (v 0).1 + 1 = a₀.1 := by
      rcases hv 0 with h | h <;> rw [h]
      · exact hgp.time
      · exact hgp2.time
    obtain ⟨F₁, f₁, R₁, S₁, hF₁, hcard₁, hineq₁, hweb₁, hvS₁, hFS₁⟩ :=
      IH v hv0W hv0t (fun i => hclu _ _ (hv 0) (hv i))
    have hsum : ∑ i, L i (v i) = L j p.2 - L j p.1 := by
      have h1 : ∀ i, L i (v i) = L i p.1 + if i = j then L j p.2 - L j p.1 else 0 := by
        intro i
        by_cases h : i = j
        · subst h
          simp only [v, ite_true]
          ring
        · simp only [v, ite_eq_right h, add_zero]
      rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib, sum_L,
        Finset.sum_ite_eq' Finset.univ j]
      simp
    rw [hsum] at hineq₁
    have hp1S : p.1 ∈ S₁ := by
      have hne : ∃ i : Fin 3, i ≠ j := by
        by_cases h : j = 0
        · exact ⟨1, by rw [h]; decide⟩
        · exact ⟨0, fun h' => h h'.symm⟩
      obtain ⟨i, hi⟩ := hne
      have := hvS₁ i
      simpa only [v, ite_eq_right hi] using this
    have hp2S : p.2 ∈ S₁ := by
      have := hvS₁ j
      simpa only [v, ite_true] using this
    obtain ⟨F', f', R', S', hFN', hF', hcard', hineq', hweb', hcS', huS', hFS'⟩ :=
      ih p.2 u hgp2 hrest hd.2
    have hlab₁ : ∀ x ∈ F₁, ∃ q ∈ [cl (s := cluSetoid W N E) p], HasLab W N E a₀ x q := by
      intro x hx
      refine ⟨_, List.mem_singleton_self _, p.1, rfl, hgp, ?_⟩
      have h0 : Clu W N E p.1 (v 0) := hclu _ _ (Or.inl rfl) (hv 0)
      refine connLE_trans h0.2 ?_
      rw [h0.1]
      exact (hF₁ x hx).2
    have hnd' : ([cl (s := cluSetoid W N E) p] ++ l.map (cl (s := cluSetoid W N E))).Nodup :=
      List.nodup_cons.2 hd
    obtain ⟨hcard, hlab⟩ := card_union_lab hlab₁ hF' hnd'
    have hfk := forkR_L hfork j
    refine ⟨F₁ ∪ F', f₁ + 1 + f', R₁ + R', ({c, p.1} ∪ S₁) ∪ S', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact (hF₁ x h).1
      · exact hFN' x h
    · exact hlab
    · rw [hcard, hcard₁, hcard']
    · push_cast
      omega
    · have e1 : Web {c, p.1} 1 := Web.edge (forkR_nbrs hfork) (forkR_nbrs (forkR_symm hfork))
      have e2 := Web.union e1 hweb₁ (z := p.1) (Or.inr rfl) hp1S
      have e3 := Web.union e2 hweb' (z := p.2) (Or.inr hp2S) hcS'
      exact e3.of_eq (by omega)
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inr huS'
    · intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact Or.inl (Or.inr (hFS₁ x h))
      · exact Or.inr (hFS' x h)

/-- **Every spanned cluster has an explanation** (the refinement operation of the paper,
iterated; induction on time). -/
theorem expl_of_cluster (hE : Excuse W N E) :
    ∀ (t : ℕ) (v : Fin 3 → Pt), v 0 ∈ W → (v 0).1 = t → (∀ j, Clu W N E (v 0) (v j)) →
      Expl W N E v := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t IH =>
  intro v hW ht hC
  by_cases hN : v 0 ∈ N
  · -- a noise point is alone in its cluster
    have hv : ∀ j, v j = v 0 := fun j => connLE_eq_of_isolated hE (Or.inr hN) rfl (hC j).2
    refine ⟨{v 0}, 0, 0, {v 0}, ?_, by simp, ?_, Web.single (v 0), fun j => hv j, by simp⟩
    · intro x hx
      rw [Finset.mem_singleton.1 hx]
      exact ⟨hN, connLE_refl _ _⟩
    · have : ∑ j, L j (v j) = 0 := by
        rw [← sum_L (v 0)]
        exact Finset.sum_congr rfl fun j _ => by rw [hv j]
      rw [this]
      simp
  · -- refinement
    have hvj : ∀ j, v j ∈ W ∧ (v j).1 = (v 0).1 ∧ v j ∉ N ∧
        ∀ i k, Conn W N E (v 0) (E i (v 0)) (E k (v j)) := by
      intro j
      obtain ⟨h1, h2, -⟩ := cause hE hW hN (hC j).2
      exact ⟨h1, (hC j).1.symm, (h2 (hC j).1.symm).1, (h2 (hC j).1.symm).2⟩
    have hgu : ∀ j, Good W N E (v 0) (E j (v j)) := fun j =>
      good_excuse hE (hC j).2 (hvj j).1 (hvj j).2.2.1 (hvj j).2.1 j
    have h₂ : Conn W N E (v 0) (E 0 (v 0)) (E 1 (v 1)) := (hvj 1).2.2.2 0 1
    have h₃ : Conn W N E (v 0) (E 0 (v 0)) (E 2 (v 2)) := (hvj 2).2.2.2 0 2
    obtain ⟨c₁, c₂, c₃, l₁, l₂, l₃, h12, h13, hl1, hl2, hl3, hnd⟩ :=
      exists_Y (s := cluSetoid W N E) (Fk := GFork W N E (v 0)) gfork_symm h₂ h₃
    have h12' : Clu W N E c₁ c₂ := h12
    have h13' : Clu W N E c₁ c₃ := h13
    have hg1 : Good W N E (v 0) c₁ := leg_good_start hl1 (hgu 0)
    have hg2 : Good W N E (v 0) c₂ := leg_good_start hl2 (hgu 1)
    have hg3 : Good W N E (v 0) c₃ := leg_good_start hl3 (hgu 2)
    have IH' : ∀ w : Fin 3 → Pt, w 0 ∈ W → (w 0).1 + 1 = (v 0).1 →
        (∀ j, Clu W N E (w 0) (w j)) → Expl W N E w := fun w hw hwt hwc =>
      IH (w 0).1 (by omega) w hw rfl hwc
    -- the centre
    let w : Fin 3 → Pt := fun i => if i = 0 then c₁ else if i = 1 then c₂ else c₃
    have hw0 : w 0 = c₁ := rfl
    have hw1 : w 1 = c₂ := rfl
    have hw2 : w 2 = c₃ := rfl
    have hwc : ∀ j, Clu W N E (w 0) (w j) := by
      intro j
      fin_cases j
      · exact clu_refl _
      · exact h12'
      · exact h13'
    obtain ⟨FC, fC, RC, SC, hFC, hcardC, hineqC, hwebC, hwS, hFSC⟩ :=
      IH' w hg1.mem hg1.time hwc
    rw [Fin.sum_univ_three, hw0, hw1, hw2] at hineqC
    rw [hw0] at hFC
    -- the three legs
    have hnd' := (List.nodup_cons.1 hnd).2
    have hAB := (List.nodup_append.1 hnd').1
    obtain ⟨F1, f1, R1, S1, hN1, hlab1, hcard1, hineq1, hweb1, hcS1, huS1, hFS1⟩ :=
      leg_expl hE IH' 0 l₁ c₁ _ hg1 hl1 (List.nodup_append.1 hAB).1
    obtain ⟨F2, f2, R2, S2, hN2, hlab2, hcard2, hineq2, hweb2, hcS2, huS2, hFS2⟩ :=
      leg_expl hE IH' 1 l₂ c₂ _ hg2 hl2 (List.nodup_append.1 hAB).2.1
    obtain ⟨F3, f3, R3, S3, hN3, hlab3, hcard3, hineq3, hweb3, hcS3, huS3, hFS3⟩ :=
      leg_expl hE IH' 2 l₃ c₃ _ hg3 hl3 (List.nodup_append.1 hnd').2.1
    obtain ⟨hc12, hl12⟩ := card_union_lab hlab1 hlab2 hAB
    obtain ⟨hc123, hl123⟩ := card_union_lab hl12 hlab3 hnd'
    have hlabC : ∀ x ∈ FC, ∃ q ∈ [Quotient.mk (cluSetoid W N E) c₁], HasLab W N E (v 0) x q :=
      fun x hx => ⟨_, List.mem_singleton_self _, c₁, rfl, hg1, (hFC x hx).2⟩
    obtain ⟨hcall, hlall⟩ := card_union_lab hlabC hl123 hnd
    -- gains of the excuses
    have g0 := hE.gain0 (v 0) hW hN
    have g1 := hE.gain1 (v 1) (hvj 1).1 (hvj 1).2.2.1
    have g2 := hE.gain2 (v 2) (hvj 2).1 (hvj 2).2.2.1
    have a0 := input_nbrs (hE.input (v 0) hW hN 0)
    have a1 := input_nbrs (hE.input (v 1) (hvj 1).1 (hvj 1).2.2.1 1)
    have a2 := input_nbrs (hE.input (v 2) (hvj 2).1 (hvj 2).2.2.1 2)
    refine ⟨FC ∪ (F1 ∪ F2 ∪ F3), fC + f1 + f2 + f3, RC + R1 + R2 + R3 + 1,
      SC ∪ S1 ∪ S2 ∪ S3 ∪ {v 0, E 0 (v 0)} ∪ {v 1, E 1 (v 1)} ∪ {v 2, E 2 (v 2)},
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      refine ⟨?_, (hlall x hx).choose_spec.2.conn⟩
      rcases Finset.mem_union.1 hx with h | h
      · exact (hFC x h).1
      · rcases Finset.mem_union.1 h with h | h
        · rcases Finset.mem_union.1 h with h | h
          · exact hN1 x h
          · exact hN2 x h
        · exact hN3 x h
    · rw [hcall, hc123, hc12, hcardC, hcard1, hcard2, hcard3]
      omega
    · rw [Fin.sum_univ_three]
      push_cast
      omega
    · have e1 := Web.union hwebC hweb1 (z := c₁) (hw0 ▸ hwS 0) hcS1
      have e2 := Web.union e1 hweb2 (z := c₂) (Or.inl (hw1 ▸ hwS 1)) hcS2
      have e3 := Web.union e2 hweb3 (z := c₃) (Or.inl (Or.inl (hw2 ▸ hwS 2))) hcS3
      have e4 := Web.union e3 (Web.edge a0.1 a0.2) (z := E 0 (v 0))
        (Or.inl (Or.inl (Or.inr huS1))) (Or.inr rfl)
      have e5 := Web.union e4 (Web.edge a1.1 a1.2) (z := E 1 (v 1))
        (Or.inl (Or.inl (Or.inr huS2))) (Or.inr rfl)
      have e6 := Web.union e5 (Web.edge a2.1 a2.2) (z := E 2 (v 2))
        (Or.inl (Or.inl (Or.inr huS3))) (Or.inr rfl)
      exact e6.of_eq (by omega)
    · intro j
      fin_cases j
      · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
    · intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hFSC x h))))))
      · rcases Finset.mem_union.1 h with h | h
        · rcases Finset.mem_union.1 h with h | h
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hFS1 x h))))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hFS2 x h)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr (hFS3 x h))))

/-- **Explanation Tree Lemma, counted form.** If excuse maps exist, then every wrong point `r`
has, for some `n ≥ 1`, a candidate set `F ∈ Cand n r` of `n` distinct noise points. -/
theorem exists_noise_set (hE : Excuse W N E) {r : Pt} (hr : r ∈ W) :
    ∃ n, 1 ≤ n ∧ ∃ F ∈ Cand n r, ∀ p ∈ F, p ∈ N := by
  obtain ⟨F, f, R, S, hF, hcard, hineq, hweb, hvS, hFS⟩ :=
    expl_of_cluster hE r.1 (fun _ => r) hr rfl (fun _ => clu_refl _)
  have hRf : R ≤ f := by
    have h0 : ∑ _j : Fin 3, L _j r = 0 := sum_L r
    rw [h0] at hineq
    omega
  obtain ⟨S', hSS', hwk⟩ := hweb.exists_tour r (hvS 0)
  obtain ⟨T, hT, hTS⟩ := hwk.exists_mem_reach
  refine ⟨f + 1, Nat.le_add_left _ _, F, mem_Cand.2 ⟨⟨T, reach_mono (by omega) hT, ?_⟩, hcard⟩,
    fun p hp => (hF p hp).1⟩
  intro x hx
  have : x ∈ (T : Set Pt) := by
    rw [hTS]
    exact hSS' (hFS x hx)
  exact this

end Toom

end Gacs
