import Gacs.CA

/-!
# Walks in the space-time graph of NEC majority, and their count

A *point* is an update `p = (t, x, y) : ℕ × ℤ × ℤ` (the computation of the state of site `(x, y)`
at time `t + 1`). The *inputs* of the update `(t + 1, x, y)` are the updates `(t, x, y)`,
`(t, x, y + 1)` and `(t, x + 1, y)`.

`nbrs p` is the set of the (at most) thirteen points reachable from `p` in one step of a walk:
`p` itself, the six points that share with `p` a membership in the input triple of some update
("fork" moves, same time), the three inputs of `p` (down "arrows") and the three updates having
`p` as an input (up arrows). This is the graph `𝐆` of Gács, *A new version of Toom's proof*
(arXiv:2105.05968), Definition "Arrows, forks", in two space dimensions (degree `12`), with a
loop added at every point.

* `Wk p q ℓ S`: there is a walk with `ℓ` steps from `p` to `q` whose set of visited points is `S`.
* `Web S ℓ`: the points of `S` are joined by a connected system of `≤ ℓ` edges.
  `Web.exists_tour`: then every point of `S` starts a closed walk of `2ℓ` steps through `S`.
* `reach ℓ p`: the finite family of the visited sets of all `ℓ`-step walks from `p`; it has at
  most `13 ^ ℓ` members, each with at most `ℓ + 1` points.
* `Cand n p`: the `n`-point subsets of the members of `reach (8 (n - 1)) p`; at most
  `2 * 26 ^ (8 (n - 1))` of them (`card_Cand_le`). This is the counting half of the Peierls
  argument: the role of the Tree Counting Lemma of the paper.
-/

namespace Gacs

namespace Toom

/-- Space-time points: `(t, x, y)`. As a type this is the type `ℕ × (ℤ × ℤ)` of updates of a
history on `ℤ × ℤ`. -/
abbrev Pt := ℕ × ℤ × ℤ

/-- The points reachable from `p` in one step of a walk. -/
def nbrs (p : Pt) : Finset Pt :=
  [p,
   (p.1, p.2.1, p.2.2 + 1), (p.1, p.2.1, p.2.2 - 1),
   (p.1, p.2.1 + 1, p.2.2), (p.1, p.2.1 - 1, p.2.2),
   (p.1, p.2.1 + 1, p.2.2 - 1), (p.1, p.2.1 - 1, p.2.2 + 1),
   (p.1 - 1, p.2.1, p.2.2), (p.1 - 1, p.2.1, p.2.2 + 1), (p.1 - 1, p.2.1 + 1, p.2.2),
   (p.1 + 1, p.2.1, p.2.2), (p.1 + 1, p.2.1, p.2.2 - 1), (p.1 + 1, p.2.1 - 1, p.2.2)].toFinset

theorem card_nbrs_le (p : Pt) : (nbrs p).card ≤ 13 :=
  (List.toFinset_card_le _).trans (le_of_eq rfl)

theorem mem_nbrs {p q : Pt} : q ∈ nbrs p ↔
    q = p ∨ q = (p.1, p.2.1, p.2.2 + 1) ∨ q = (p.1, p.2.1, p.2.2 - 1) ∨
    q = (p.1, p.2.1 + 1, p.2.2) ∨ q = (p.1, p.2.1 - 1, p.2.2) ∨
    q = (p.1, p.2.1 + 1, p.2.2 - 1) ∨ q = (p.1, p.2.1 - 1, p.2.2 + 1) ∨
    q = (p.1 - 1, p.2.1, p.2.2) ∨ q = (p.1 - 1, p.2.1, p.2.2 + 1) ∨
    q = (p.1 - 1, p.2.1 + 1, p.2.2) ∨
    q = (p.1 + 1, p.2.1, p.2.2) ∨ q = (p.1 + 1, p.2.1, p.2.2 - 1) ∨
    q = (p.1 + 1, p.2.1 - 1, p.2.2) := by
  simp [nbrs]

theorem self_mem_nbrs (p : Pt) : p ∈ nbrs p := mem_nbrs.2 (Or.inl rfl)

attribute [irreducible] nbrs

/-! ## Walks -/

/-- `Wk p q ℓ S`: there is a walk `p = p₀, p₁, …, p_ℓ = q` with `p_{k+1} ∈ nbrs p_k` and
`S = {p₀, …, p_ℓ}`. -/
inductive Wk : Pt → Pt → ℕ → Set Pt → Prop
  | nil (p : Pt) : Wk p p 0 {p}
  | cons {p q r : Pt} {ℓ : ℕ} {S : Set Pt} : q ∈ nbrs p → Wk q r ℓ S → Wk p r (ℓ + 1) (insert p S)

theorem Wk.start_mem {p q : Pt} {ℓ : ℕ} {S : Set Pt} (h : Wk p q ℓ S) : p ∈ S := by
  cases h with
  | nil => exact rfl
  | cons _ _ => exact Set.mem_insert _ _

theorem Wk.trans {p q r : Pt} {ℓ ℓ' : ℕ} {S S' : Set Pt} (h : Wk p q ℓ S) (h' : Wk q r ℓ' S') :
    Wk p r (ℓ + ℓ') (S ∪ S') := by
  induction h with
  | nil p =>
    have : ({p} : Set Pt) ∪ S' = S' := Set.union_eq_self_of_subset_left (by
      simpa using h'.start_mem)
    rw [this, Nat.zero_add]
    exact h'
  | @cons p q r₀ ℓ S hq _ ih =>
    have e : ℓ + 1 + ℓ' = (ℓ + ℓ') + 1 := by omega
    rw [e, Set.insert_union]
    exact Wk.cons hq (ih h')

/-- A walk can be cut at any visited point. -/
theorem Wk.split {p q : Pt} {ℓ : ℕ} {S : Set Pt} (h : Wk p q ℓ S) {z : Pt} (hz : z ∈ S) :
    ∃ (a b : ℕ) (A B : Set Pt), Wk p z a A ∧ Wk z q b B ∧ a + b = ℓ ∧ A ∪ B = S := by
  induction h with
  | nil p =>
    have : z = p := hz
    subst this
    exact ⟨0, 0, {z}, {z}, Wk.nil z, Wk.nil z, rfl, by simp⟩
  | @cons p q r ℓ S hq hw ih =>
    by_cases hzS : z ∈ S
    · obtain ⟨a, b, A, B, h1, h2, hab, hAB⟩ := ih hzS
      refine ⟨a + 1, b, insert p A, B, Wk.cons hq h1, h2, by omega, ?_⟩
      rw [Set.insert_union, hAB]
    · have : z = p := by
        rcases hz with h | h
        · exact h
        · exact absurd h hzS
      subst this
      refine ⟨0, ℓ + 1, {z}, insert z S, Wk.nil z, Wk.cons hq hw, by omega, ?_⟩
      simp

/-- A closed walk can be extended by a closed walk at any visited point. -/
theorem Wk.splice {p z : Pt} {ℓ ℓ' : ℕ} {S S' : Set Pt} (h : Wk p p ℓ S) (hz : z ∈ S)
    (h' : Wk z z ℓ' S') : Wk p p (ℓ + ℓ') (S ∪ S') := by
  obtain ⟨a, b, A, B, h1, h2, hab, hAB⟩ := h.split hz
  have := (h1.trans h').trans h2
  have e1 : a + ℓ' + b = ℓ + ℓ' := by omega
  have e2 : A ∪ S' ∪ B = S ∪ S' := by
    rw [← hAB]
    ext x
    simp only [Set.mem_union]
    tauto
  rw [e1, e2] at this
  exact this

/-! ## Webs -/

/-- `Web S ℓ`: the set `S` is the vertex set of a connected system of `ℓ` edges of the walk
graph (with multiplicity). -/
inductive Web : Set Pt → ℕ → Prop
  | single (p : Pt) : Web {p} 0
  | edge {p q : Pt} : q ∈ nbrs p → p ∈ nbrs q → Web {p, q} 1
  | union {S S' : Set Pt} {ℓ ℓ' : ℕ} {z : Pt} :
      Web S ℓ → Web S' ℓ' → z ∈ S → z ∈ S' → Web (S ∪ S') (ℓ + ℓ')

/-- Every point of a web with `ℓ` edges starts a closed walk of `2ℓ` steps visiting the whole
web. -/
theorem Web.exists_tour {S : Set Pt} {ℓ : ℕ} (h : Web S ℓ) :
    ∀ p ∈ S, ∃ S', S ⊆ S' ∧ Wk p p (2 * ℓ) S' := by
  induction h with
  | single p =>
    intro q hq
    have : q = p := hq
    subst this
    exact ⟨{q}, subset_rfl, Wk.nil q⟩
  | @edge p q hq hp =>
    intro r hr
    rcases hr with rfl | hr
    · refine ⟨insert r (insert q {r}), ?_, Wk.cons hq (Wk.cons hp (Wk.nil r))⟩
      intro x hx
      rcases hx with rfl | hx
      · exact Set.mem_insert _ _
      · have : x = q := hx
        subst this
        exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · have : r = q := hr
      subst this
      refine ⟨insert r (insert p {r}), ?_, Wk.cons hp (Wk.cons hq (Wk.nil r))⟩
      intro x hx
      rcases hx with rfl | hx
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · have : x = r := hx
        subst this
        exact Set.mem_insert _ _
  | @union S S' ℓ ℓ' z _ _ hz hz' ih ih' =>
    intro p hp
    have e : 2 * (ℓ + ℓ') = 2 * ℓ + 2 * ℓ' := by omega
    have e' : 2 * (ℓ + ℓ') = 2 * ℓ' + 2 * ℓ := by omega
    rcases hp with hp | hp
    · obtain ⟨T, hT, hw⟩ := ih p hp
      obtain ⟨T', hT', hw'⟩ := ih' z hz'
      refine ⟨T ∪ T', Set.union_subset_union hT hT', ?_⟩
      rw [e]
      exact hw.splice (hT hz) hw'
    · obtain ⟨T, hT, hw⟩ := ih z hz
      obtain ⟨T', hT', hw'⟩ := ih' p hp
      refine ⟨T' ∪ T, ?_, ?_⟩
      · rw [Set.union_comm]
        exact Set.union_subset_union hT' hT
      · rw [e']
        exact hw'.splice (hT' hz') hw

/-! ## Counting -/

/-- The visited sets of the `ℓ`-step walks from `p`. -/
def reach : ℕ → Pt → Finset (Finset Pt)
  | 0, p => {{p}}
  | ℓ + 1, p => (nbrs p).biUnion fun q => (reach ℓ q).image (insert p)

theorem card_reach_le (ℓ : ℕ) (p : Pt) : (reach ℓ p).card ≤ 13 ^ ℓ := by
  induction ℓ generalizing p with
  | zero => simp [reach]
  | succ ℓ ih =>
    calc (reach (ℓ + 1) p).card
        ≤ ∑ q ∈ nbrs p, ((reach ℓ q).image (insert p)).card := Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ nbrs p, 13 ^ ℓ :=
          Finset.sum_le_sum fun q _ => Finset.card_image_le.trans (ih q)
      _ = (nbrs p).card * 13 ^ ℓ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 13 * 13 ^ ℓ := Nat.mul_le_mul_right _ (card_nbrs_le p)
      _ = 13 ^ (ℓ + 1) := by rw [pow_succ, Nat.mul_comm]

theorem card_le_of_mem_reach {ℓ : ℕ} {p : Pt} {T : Finset Pt} (h : T ∈ reach ℓ p) :
    T.card ≤ ℓ + 1 := by
  induction ℓ generalizing p T with
  | zero =>
    have : T = {p} := by simpa [reach] using h
    simp [this]
  | succ ℓ ih =>
    simp only [reach, Finset.mem_biUnion, Finset.mem_image] at h
    obtain ⟨q, -, T', hT', rfl⟩ := h
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (ih hT'))

theorem self_mem_of_mem_reach {ℓ : ℕ} {p : Pt} {T : Finset Pt} (h : T ∈ reach ℓ p) : p ∈ T := by
  cases ℓ with
  | zero =>
    have : T = {p} := by simpa [reach] using h
    simp [this]
  | succ ℓ =>
    simp only [reach, Finset.mem_biUnion, Finset.mem_image] at h
    obtain ⟨q, -, T', -, rfl⟩ := h
    exact Finset.mem_insert_self _ _

/-- Walks may wait: `reach` is monotone in the number of steps. -/
theorem reach_succ {ℓ : ℕ} {p : Pt} {T : Finset Pt} (h : T ∈ reach ℓ p) : T ∈ reach (ℓ + 1) p := by
  simp only [reach, Finset.mem_biUnion, Finset.mem_image]
  exact ⟨p, self_mem_nbrs p, T, h, Finset.insert_eq_of_mem (self_mem_of_mem_reach h)⟩

theorem reach_mono {ℓ ℓ' : ℕ} (hℓ : ℓ ≤ ℓ') {p : Pt} {T : Finset Pt} (h : T ∈ reach ℓ p) :
    T ∈ reach ℓ' p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hℓ
  induction k with
  | zero => exact h
  | succ k ih => exact reach_succ (ih (Nat.le_add_right _ _))

theorem Wk.exists_mem_reach {p q : Pt} {ℓ : ℕ} {S : Set Pt} (h : Wk p q ℓ S) :
    ∃ T ∈ reach ℓ p, (T : Set Pt) = S := by
  induction h with
  | nil p => exact ⟨{p}, by simp [reach], by simp⟩
  | @cons p q r ℓ S hq _ ih =>
    obtain ⟨T, hT, rfl⟩ := ih
    refine ⟨insert p T, ?_, by simp⟩
    simp only [reach, Finset.mem_biUnion, Finset.mem_image]
    exact ⟨q, hq, T, hT, rfl⟩

/-- **Candidate sets.** The `n`-element sets of points that lie on a walk of `8 (n - 1)` steps
from `p`. -/
def Cand (n : ℕ) (p : Pt) : Finset (Finset Pt) :=
  (reach (8 * (n - 1)) p).biUnion fun T => T.powerset.filter fun F => F.card = n

theorem mem_Cand {n : ℕ} {p : Pt} {F : Finset Pt} :
    F ∈ Cand n p ↔ (∃ T ∈ reach (8 * (n - 1)) p, F ⊆ T) ∧ F.card = n := by
  simp only [Cand, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨T, hT, hF, hc⟩
    exact ⟨⟨T, hT, hF⟩, hc⟩
  · rintro ⟨⟨T, hT, hF⟩, hc⟩
    exact ⟨T, hT, hF, hc⟩

theorem card_of_mem_Cand {n : ℕ} {p : Pt} {F : Finset Pt} (h : F ∈ Cand n p) : F.card = n :=
  (mem_Cand.1 h).2

/-- **Counting bound.** There are at most `2 · 26 ^ (8 (n - 1))` candidate sets of size `n`. -/
theorem card_Cand_le (n : ℕ) (p : Pt) : (Cand n p).card ≤ 2 * 26 ^ (8 * (n - 1)) := by
  set ℓ := 8 * (n - 1) with hℓ
  calc (Cand n p).card
      ≤ ∑ T ∈ reach ℓ p, (T.powerset.filter fun F => F.card = n).card := Finset.card_biUnion_le
    _ ≤ ∑ _T ∈ reach ℓ p, 2 ^ (ℓ + 1) := by
        refine Finset.sum_le_sum fun T hT => ?_
        calc (T.powerset.filter fun F => F.card = n).card
            ≤ T.powerset.card := Finset.card_filter_le _ _
          _ = 2 ^ T.card := Finset.card_powerset T
          _ ≤ 2 ^ (ℓ + 1) := Nat.pow_le_pow_right (by norm_num) (card_le_of_mem_reach hT)
    _ = (reach ℓ p).card * 2 ^ (ℓ + 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 13 ^ ℓ * 2 ^ (ℓ + 1) := Nat.mul_le_mul_right _ (card_reach_le ℓ p)
    _ = 2 * 26 ^ ℓ := by
        have : (26 : ℕ) ^ ℓ = 13 ^ ℓ * 2 ^ ℓ := by rw [← Nat.mul_pow]
        rw [this, pow_succ]
        ring

end Toom

end Gacs
