import Gacs.ToomCount

/-!
# Toom's theorem for NEC majority on the finite torus

The torus is `ZMod m × ZMod m` (for `m ≥ 2`); NEC majority there (`necStepTorus m`) reads the
sites `i`, `i + (0,1)` and `i + (1,0)` modulo `m`. The statement is the domination form of
`toom_nec_defects_dominated` with torus sites: a random thermal set `Θ ω` of torus updates with
the product bound `P {ω | A ⊆ Θ ω} ≤ ε ^ |A|` for every finite set `A` of torus updates, and a
random field of marks `ζ ω` on the torus that starts all-good and is written good at every
update outside `Θ ω` whose NEC majority is good (updates carry the input time, as in
`violSetT`). Then (`toom_nec_torus_defects_dominated`), for `0 ≤ ε < 1 / (2 · 104 ^ 4)` and
`m ≥ 2`, at every time `t` and site `i`,

  `P {ω | ζ ω t i = false} ≤ 4 ε + 2 (t + m - 1) m² · 26 ^ (m - 1) · ε ^ ⌈m / 12⌉`,

hence (`toom_nec_torus_defects_dominated_rpow`) at most
`4 ε + 2 (t + m - 1) m² (26 ε ^ (1/12)) ^ (m - 1)`, and (`toom_nec_torus_manuscript_form`, for
`m ≥ 4` and `t ≥ 1`) at most `50 ε + 48 · 288³ · t · m² · (288 ε ^ (1/12)) ^ (m - 4)`.

## Proof

* **Lifting.** `ζ` and `Θ` are lifted to the `m`-periodic field `j ↦ ζ ω t (j mod m)` on
  `ℤ × ℤ` and to the preimage of `Θ ω` under the projection `ptProj m`. NEC majority commutes
  with the projection (`necStep_lift`), so the lifted field satisfies the hypotheses of
  `nec_exists_thermal_set` on `ℤ²`.
* **Explanation with spread.** The explanation lemma `expl_of_cluster` is read once more at the
  root (`exists_noise_set_spread`, the proof of `exists_noise_set`), keeping two facts that
  `exists_noise_set` forgets: the noise points have times at most that of the root, and they lie
  in a connected system of at most `4 (n - 1)` edges, so any two of them differ by at most
  `4 (n - 1)` in each coordinate (`Web.spread`).
* **Small explanations.** If `4 (n - 1) < m`, the `n` noise points have distinct images on the
  torus (`Spread.injOn_ptProj`), and the count of rooted candidates applies unchanged.
* **Large explanations (separator).** Otherwise the noise points lie on a walk of `8 (n - 1)`
  steps (the definition of `Cand`). Cutting it into blocks of `m - 1` steps (`exists_block`),
  one block carries at least `n / (⌊8 (n - 1) / (m - 1)⌋ + 1)` of them, which is at least
  `m / 12` because `4 (n - 1) ≥ m` (`block_size_arith`). The visited set of a block has spread
  `≤ m - 1`, so these points have distinct images. For a defect at time `t + 1` the noise
  points have input times `≤ t`, so the block starts at a time `< t + m`; translating it by a
  multiple of `m` (`reach_shiftPt`) brings its start into the box `[0, t + m) × [0, m)²`. So
  `⌈m / 12⌉` of its points form a set of `blockFamily m (t + m) ⌈m / 12⌉`, a family that does
  not depend on the history and has at most `(t + m) m² · 13 ^ (m - 1) · 2 ^ m` members
  (`card_blockFamily_le`). The deterministic statement is `torus_defect_explained`.
* **Union bound** on `Ω`, as in `measure_defect_succ_le`; the product bound is applied only to
  images of sets on which the projection is injective (`measure_torus_event_le`).

No measurability is assumed, as in `ToomDomination.lean`.
-/
open MeasureTheory
open scoped ENNReal

namespace Gacs

/-- **NEC majority on the torus** `(ℤ/m)²`: the new state of `i` is the majority of the states
of `i`, `i + (0,1)` and `i + (1,0)`, modulo `m`. -/
def necStepTorus (m : ℕ) : Step (ZMod m × ZMod m) Bool :=
  fun c i => maj (c i) (c (i.1, i.2 + 1)) (c (i.1 + 1, i.2))

namespace Toom

/-! ## Projection to the torus -/

/-- Reduction of a site of `ℤ²` modulo `m`. -/
def torusProj (m : ℕ) (i : ℤ × ℤ) : ZMod m × ZMod m := ((i.1 : ZMod m), (i.2 : ZMod m))

/-- Reduction of a space-time point modulo `m` in both space coordinates. -/
def ptProj (m : ℕ) (p : Pt) : ℕ × (ZMod m × ZMod m) := (p.1, torusProj m p.2)

/-- NEC majority commutes with reduction modulo `m`. -/
theorem necStep_lift (m : ℕ) (c : ZMod m × ZMod m → Bool) (i : ℤ × ℤ) :
    necStep (fun j => c (torusProj m j)) i = necStepTorus m c (torusProj m i) := by
  simp [necStep, necStepTorus, torusProj]

/-! ## Spread of a set of points -/

/-- Any two points of `S` differ by at most `d` in time and in each space coordinate. -/
def Spread (d : ℕ) (S : Set Pt) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, (p.1 : ℤ) - q.1 ≤ d ∧ p.2.1 - q.2.1 ≤ d ∧ p.2.2 - q.2.2 ≤ d

theorem Spread.mono {d d' : ℕ} {S : Set Pt} (h : Spread d S) (hd : d ≤ d') : Spread d' S := by
  intro p hp q hq
  obtain ⟨h1, h2, h3⟩ := h p hp q hq
  have : (d : ℤ) ≤ d' := by exact_mod_cast hd
  exact ⟨h1.trans this, h2.trans this, h3.trans this⟩

theorem Spread.subset {d : ℕ} {S S' : Set Pt} (h : Spread d S) (hS : S' ⊆ S) : Spread d S' :=
  fun p hp q hq => h p (hS hp) q (hS hq)

/-- A step of a walk changes every coordinate by at most one. -/
theorem nbrs_diff {p q : Pt} (h : q ∈ nbrs p) :
    (q.1 : ℤ) - p.1 ≤ 1 ∧ (p.1 : ℤ) - q.1 ≤ 1 ∧ q.2.1 - p.2.1 ≤ 1 ∧ p.2.1 - q.2.1 ≤ 1 ∧
      q.2.2 - p.2.2 ≤ 1 ∧ p.2.2 - q.2.2 ≤ 1 := by
  obtain ⟨t, x, y⟩ := p
  rw [mem_nbrs] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega

/-- A connected system of `ℓ` edges has spread at most `ℓ`. -/
theorem Web.spread {S : Set Pt} {ℓ : ℕ} (h : Web S ℓ) : Spread ℓ S := by
  induction h with
  | single p =>
    intro a ha b hb
    rw [Set.mem_singleton_iff] at ha hb
    subst ha hb
    exact ⟨by omega, by omega, by omega⟩
  | @edge p q hq _ =>
    have := nbrs_diff hq
    intro a ha b hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      exact ⟨by omega, by omega, by omega⟩
  | @union S S' ℓ ℓ' z _ _ hz hz' ih ih' =>
    intro a ha b hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · obtain ⟨h1, h2, h3⟩ := ih a ha b hb
      exact ⟨by omega, by omega, by omega⟩
    · obtain ⟨h1, h2, h3⟩ := ih a ha z hz
      obtain ⟨h4, h5, h6⟩ := ih' z hz' b hb
      exact ⟨by omega, by omega, by omega⟩
    · obtain ⟨h1, h2, h3⟩ := ih' a ha z hz'
      obtain ⟨h4, h5, h6⟩ := ih z hz b hb
      exact ⟨by omega, by omega, by omega⟩
    · obtain ⟨h1, h2, h3⟩ := ih' a ha b hb
      exact ⟨by omega, by omega, by omega⟩

/-- The visited set of a walk of `L` steps has spread at most `L`. -/
theorem reach_spread {L : ℕ} {a : Pt} {T : Finset Pt} (h : T ∈ reach L a) :
    Spread L (T : Set Pt) := by
  induction L generalizing a T with
  | zero =>
    have : T = {a} := by simpa [reach] using h
    subst this
    intro p hp q hq
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hp hq
    subst hp hq
    exact ⟨by omega, by omega, by omega⟩
  | succ L ih =>
    simp only [reach, Finset.mem_biUnion, Finset.mem_image] at h
    obtain ⟨q, hq, T', hT', rfl⟩ := h
    have hs := ih hT'
    have hqT : q ∈ (T' : Set Pt) := self_mem_of_mem_reach hT'
    have hd := nbrs_diff hq
    intro x hx y hy
    simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact ⟨by omega, by omega, by omega⟩
    · obtain ⟨h1, h2, h3⟩ := hs q hqT y hy
      exact ⟨by omega, by omega, by omega⟩
    · obtain ⟨h1, h2, h3⟩ := hs x hx q hqT
      exact ⟨by omega, by omega, by omega⟩
    · obtain ⟨h1, h2, h3⟩ := hs x hx y hy
      exact ⟨by omega, by omega, by omega⟩

/-- Distinct points of a set of spread `< m` have distinct images on the torus. -/
theorem Spread.injOn_ptProj {m d : ℕ} {S : Set Pt} (h : Spread d S) (hd : d < m) :
    Set.InjOn (ptProj m) S := by
  intro p hp q hq hpq
  simp only [ptProj, torusProj, Prod.mk.injEq] at hpq
  obtain ⟨ht, hx, hy⟩ := hpq
  obtain ⟨-, h2, h3⟩ := h p hp q hq
  obtain ⟨-, h2', h3'⟩ := h q hq p hp
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hx hy
  have ex : q.2.1 - p.2.1 = 0 :=
    Int.eq_zero_of_abs_lt_dvd hx (by rw [abs_lt]; constructor <;> omega)
  have ey : q.2.2 - p.2.2 = 0 :=
    Int.eq_zero_of_abs_lt_dvd hy (by rw [abs_lt]; constructor <;> omega)
  exact Prod.ext ht (Prod.ext (by omega) (by omega))

/-! ## Translation and splitting of walks -/

/-- Translation of a point by `(dx, dy)` in space. -/
def shiftPt (dx dy : ℤ) (p : Pt) : Pt := (p.1, p.2.1 + dx, p.2.2 + dy)

theorem shiftPt_injective (dx dy : ℤ) : Function.Injective (shiftPt dx dy) := by
  intro p q h
  simp only [shiftPt, Prod.mk.injEq] at h
  exact Prod.ext h.1 (Prod.ext (by linarith [h.2.1]) (by linarith [h.2.2]))

/-- Translation by a multiple of `m` does not change the image on the torus. -/
theorem ptProj_shiftPt (m : ℕ) (c c' : ℤ) (p : Pt) :
    ptProj m (shiftPt (-(m * c)) (-(m * c')) p) = ptProj m p := by
  simp [ptProj, shiftPt, torusProj]

theorem nbrs_shiftPt {p q : Pt} (h : q ∈ nbrs p) (dx dy : ℤ) :
    shiftPt dx dy q ∈ nbrs (shiftPt dx dy p) := by
  obtain ⟨t, x, y⟩ := p
  rw [mem_nbrs] at h ⊢
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    simp only [shiftPt, Prod.mk.injEq, true_and, and_true] <;>
    repeat (first | (left; first | trivial | omega) | right)
  omega

/-- Walks are invariant under translations in space. -/
theorem reach_shiftPt (dx dy : ℤ) {L : ℕ} {a : Pt} {T : Finset Pt} (h : T ∈ reach L a) :
    T.image (shiftPt dx dy) ∈ reach L (shiftPt dx dy a) := by
  induction L generalizing a T with
  | zero =>
    have : T = {a} := by simpa [reach] using h
    subst this
    simp [reach]
  | succ L ih =>
    simp only [reach, Finset.mem_biUnion, Finset.mem_image] at h ⊢
    obtain ⟨q, hq, T', hT', rfl⟩ := h
    exact ⟨shiftPt dx dy q, nbrs_shiftPt hq dx dy, T'.image (shiftPt dx dy), ih hT',
      (Finset.image_insert _ _ _).symm⟩

/-- A walk of `k + j` steps is a walk of `k` steps followed by a walk of `j` steps. -/
theorem reach_split (j : ℕ) : ∀ (k : ℕ) {p : Pt} {T : Finset Pt}, T ∈ reach (k + j) p →
    ∃ q A B, A ∈ reach k p ∧ B ∈ reach j q ∧ q ∈ A ∧ A ∪ B = T := by
  intro k
  induction k with
  | zero =>
    intro p T h
    rw [Nat.zero_add] at h
    refine ⟨p, {p}, T, by simp [reach], h, by simp, ?_⟩
    rw [Finset.union_eq_right]
    exact Finset.singleton_subset_iff.2 (self_mem_of_mem_reach h)
  | succ k ih =>
    intro p T h
    rw [show k + 1 + j = (k + j) + 1 by omega] at h
    simp only [reach, Finset.mem_biUnion, Finset.mem_image] at h
    obtain ⟨p', hp', T', hT', rfl⟩ := h
    obtain ⟨q, A, B, hA, hB, hq, hAB⟩ := ih hT'
    refine ⟨q, insert p A, B, ?_, hB, Finset.mem_insert_of_mem hq, ?_⟩
    · simp only [reach, Finset.mem_biUnion, Finset.mem_image]
      exact ⟨p', hp', A, hA, rfl⟩
    · rw [Finset.insert_union, hAB]

/-- **Pigeonhole over blocks.** If `F` lies in the visited set of a walk of `ℓ` steps, then
some walk of `L ≥ 1` steps visits at least `|F| / (⌊ℓ / L⌋ + 1)` points of `F`. -/
theorem exists_block {L : ℕ} (hL : 1 ≤ L) : ∀ (ℓ : ℕ) {p : Pt} {T : Finset Pt},
    T ∈ reach ℓ p → ∀ F : Finset Pt, F ⊆ T →
      ∃ a U, U ∈ reach L a ∧ F.card ≤ (F ∩ U).card * (ℓ / L + 1) := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ IH =>
  intro p T hT F hF
  by_cases hℓ : ℓ ≤ L
  · refine ⟨p, T, reach_mono hℓ hT, ?_⟩
    rw [Finset.inter_eq_left.2 hF]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  · push Not at hℓ
    have hT' : T ∈ reach (L + (ℓ - L)) p := by rwa [Nat.add_sub_cancel' hℓ.le]
    obtain ⟨q, A, B, hA, hB, _, hAB⟩ := reach_split (ℓ - L) L hT'
    obtain ⟨a, U, hU, hcard⟩ :=
      IH (ℓ - L) (by omega) hB (F ∩ B) Finset.inter_subset_right
    have hdiv : ℓ / L = (ℓ - L) / L + 1 := by
      conv_lhs => rw [show ℓ = (ℓ - L) + L by omega]
      exact Nat.add_div_right _ (by omega)
    have hsplit : F.card ≤ (F ∩ A).card + (F ∩ B).card := by
      calc F.card = (F ∩ (A ∪ B)).card := by rw [hAB, Finset.inter_eq_left.2 hF]
        _ = ((F ∩ A) ∪ (F ∩ B)).card := by rw [Finset.inter_union_distrib_left]
        _ ≤ _ := Finset.card_union_le _ _
    have hmono : (F ∩ B ∩ U).card ≤ (F ∩ U).card := Finset.card_le_card (by
      intro x hx
      simp only [Finset.mem_inter] at hx ⊢
      exact ⟨hx.1.1, hx.2⟩)
    rw [hdiv]
    set K := (ℓ - L) / L
    by_cases hc : (F ∩ U).card ≤ (F ∩ A).card
    · refine ⟨p, A, hA, ?_⟩
      nlinarith [Nat.mul_le_mul_right (K + 1) hmono, Nat.mul_le_mul_right (K + 1) hc]
    · refine ⟨a, U, hU, ?_⟩
      push Not at hc
      nlinarith [Nat.mul_le_mul_right (K + 1) hmono, Nat.mul_le_mul_right (K + 1) hc.le]

/-- The arithmetic of the separator step: `n = f + 1` points on a walk of `8 f` steps with
`4 f ≥ m`, cut into blocks of `m - 1` steps, give a block with at least `m / 12` of them. -/
theorem block_size_arith {m f g : ℕ} (hm : 2 ≤ m) (hf : m ≤ 4 * f)
    (h : f + 1 ≤ g * (8 * f / (m - 1) + 1)) : m ≤ 12 * g := by
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  have hqM : 8 * f / M * M ≤ 8 * f := Nat.div_mul_le_self _ _
  set q := 8 * f / M
  by_contra hlt
  have h12 : 12 * g ≤ M := by omega
  have e1 : (f + 1) * M ≤ g * (q + 1) * M := Nat.mul_le_mul_right M h
  have e2 : g * (q * M) ≤ g * (8 * f) := Nat.mul_le_mul_left g hqM
  have e3 : g * (M + 1) ≤ g * (4 * f) := Nat.mul_le_mul_left g hf
  have e4 : 12 * g * f ≤ M * f := Nat.mul_le_mul_right f h12
  nlinarith

/-! ## The family of blocks -/

/-- The `k`-point subsets of the visited sets of the walks of `m - 1` steps that start at a
point `(s, x, y)` with `s < S` and `0 ≤ x, y < m`. -/
def blockFamily (m S k : ℕ) : Finset (Finset Pt) :=
  (Finset.range S ×ˢ (Finset.Ico (0 : ℤ) m ×ˢ Finset.Ico (0 : ℤ) m)).biUnion fun a =>
    (reach (m - 1) a).biUnion fun T => T.powerset.filter fun G => G.card = k

theorem mem_blockFamily_of {m S k : ℕ} {a : Pt} (ha : a.1 < S) (hx0 : 0 ≤ a.2.1)
    (hx : a.2.1 < m) (hy0 : 0 ≤ a.2.2) (hy : a.2.2 < m) {T G : Finset Pt}
    (hT : T ∈ reach (m - 1) a) (hG : G ⊆ T) (hc : G.card = k) : G ∈ blockFamily m S k := by
  unfold blockFamily
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset, Finset.mem_product,
    Finset.mem_range, Finset.mem_Ico]
  exact ⟨a, ⟨ha, ⟨hx0, hx⟩, ⟨hy0, hy⟩⟩, T, hT, hG, hc⟩

theorem card_of_mem_blockFamily {m S k : ℕ} {G : Finset Pt} (h : G ∈ blockFamily m S k) :
    G.card = k := by
  unfold blockFamily at h
  simp only [Finset.mem_biUnion, Finset.mem_filter] at h
  obtain ⟨_, _, _, _, _, hc⟩ := h
  exact hc

/-- The family of blocks has at most `S · m² · 13 ^ (m - 1) · 2 ^ m` members. -/
theorem card_blockFamily_le (m S k : ℕ) (hm : 1 ≤ m) :
    (blockFamily m S k).card ≤ S * (m * m) * (13 ^ (m - 1) * 2 ^ m) := by
  unfold blockFamily
  refine Finset.card_biUnion_le.trans ?_
  have hbox : (Finset.range S ×ˢ (Finset.Ico (0 : ℤ) m ×ˢ Finset.Ico (0 : ℤ) m)).card =
      S * (m * m) := by
    simp [Finset.card_product, Int.card_Ico]
  rw [← hbox, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun a _ => ?_
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ T ∈ reach (m - 1) a, (T.powerset.filter fun G => G.card = k).card
      ≤ ∑ _T ∈ reach (m - 1) a, 2 ^ m := by
        refine Finset.sum_le_sum fun T hT => ?_
        calc (T.powerset.filter fun G => G.card = k).card ≤ T.powerset.card :=
              Finset.card_filter_le _ _
          _ = 2 ^ T.card := Finset.card_powerset T
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num)
              (by have := card_le_of_mem_reach hT; omega)
    _ = (reach (m - 1) a).card * 2 ^ m := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 13 ^ (m - 1) * 2 ^ m := Nat.mul_le_mul_right _ (card_reach_le _ a)

/-! ## Explanations with spread -/

theorem connLE_time_le {W N : Set Pt} {E : Fin 3 → Pt → Pt} {t : ℕ} {p q : Pt}
    (h : ConnLE W N E t p q) (hp : p.1 ≤ t) : q.1 ≤ t := by
  induction h with
  | refl => exact hp
  | tail _ hbc _ => exact hbc.2.2

/-- **Explanation Tree Lemma with spread.** The conclusion of `exists_noise_set`, together with
two facts from the same explanation: the noise points have times at most that of `r`, and any
two of them differ by at most `4 (n - 1)` in each coordinate. -/
theorem exists_noise_set_spread {W N : Set Pt} {E : Fin 3 → Pt → Pt} (hE : Excuse W N E)
    {r : Pt} (hr : r ∈ W) :
    ∃ n, 1 ≤ n ∧ ∃ F ∈ Cand n r, F ∈ treeCand (n-1) r ∧
      (∀ p ∈ F, p ∈ N) ∧ (∀ p ∈ F, p.1 ≤ r.1) ∧
      Spread (4 * (n - 1)) (F : Set Pt) := by
  obtain ⟨F, f, R, S, hF, hcard, hineq, hweb, hvS, hFS⟩ :=
    expl_of_cluster hE r.1 (fun _ => r) hr rfl (fun _ => clu_refl _)
  have hRf : R ≤ f := by
    have h0 : ∑ _j : Fin 3, L _j r = 0 := sum_L r
    rw [h0] at hineq
    omega
  obtain ⟨S', hSS', hwk⟩ := hweb.exists_tour r (hvS 0)
  obtain ⟨T, hT, hTS⟩ := hwk.exists_mem_reach
  refine ⟨f + 1, Nat.le_add_left _ _, F, mem_Cand.2 ⟨⟨T, reach_mono (by omega) hT, ?_⟩, hcard⟩,
    hweb.treeCand_mem (by omega) (hvS 0) hFS (by simpa using hcard),
    fun p hp => (hF p hp).1, fun p hp => connLE_time_le (hF p hp).2 le_rfl, ?_⟩
  · intro x hx
    have : x ∈ (T : Set Pt) := by
      rw [hTS]
      exact hSS' (hFS x hx)
    exact this
  · rw [Nat.add_sub_cancel]
    exact (hweb.spread.mono (by omega)).subset fun x hx => hFS x hx

/-- **Explanation lemma for a dominated field on `ℤ²`, with spread.** The conclusion of
`nec_exists_thermal_set` together with the time bound and the spread bound of
`exists_noise_set_spread`. -/
theorem nec_exists_thermal_set_spread {Θ : Set Pt} {ζ : History (ℤ × ℤ) Bool}
    (h0 : ∀ i, ζ 0 i = true)
    (hstep : ∀ t i, (t, i) ∉ Θ → necStep (ζ t) i = true → ζ (t + 1) i = true) {t : ℕ}
    {i : ℤ × ℤ} (h : ζ (t + 1) i = false) :
    ∃ n, 1 ≤ n ∧ ∃ F ∈ Cand n (t, i), F ∈ treeCand (n-1) (t, i) ∧
      (∀ p ∈ F, p ∈ Θ) ∧ (∀ p ∈ F, p.1 ≤ t) ∧
      Spread (4 * (n - 1)) (F : Set Pt) := by
  have hlow : lowHistory necStep Θ (t + 1) i = false := by
    have hle := lowHistory_le_of_good necStep_monotone h0 hstep (t + 1) i
    rw [h] at hle
    cases hl : lowHistory necStep Θ (t + 1) i
    · rfl
    · rw [hl] at hle
      exact absurd hle (by decide)
  obtain ⟨n, hn, F, hF, htree, hv, ht, hs⟩ :=
    exists_noise_set_spread (nec_excuse (lowHistory_zero necStep Θ)) (r := (t, i)) hlow
  exact ⟨n, hn, F, hF, htree, fun p hp => violSet_lowHistory_subset necStep Θ (hv p hp), ht, hs⟩

/-! ## The deterministic statement on the torus -/

/-- **Explanation of a defect on the torus** (deterministic). Let `Θ` be a set of torus updates
and let the torus field `ζ` start all-`true` and be `true` at time `t + 1` at every site `j`
with `(t, j) ∉ Θ` whose NEC majority at time `t` is `true`. If `ζ (t + 1) (i mod m) = false`
for a site `i` of `ℤ²`, then either

* for some `n ≥ 1` a candidate set `F ∈ Cand n (t, i)` (the family of `ℤ²`, at most
  `2 · 104 ^ (4 (n - 1))` rooted candidates) has distinct images on the torus, all in `Θ`; or
* a set `G` of the family `blockFamily m (t + m) ⌈m / 12⌉` (at most
  `(t + m) m² · 13 ^ (m - 1) · 2 ^ m` sets of `⌈m / 12⌉` points) has distinct images on the
  torus, all in `Θ`. -/
theorem torus_defect_explained {m : ℕ} (hm : 2 ≤ m) {Θ : Set (ℕ × (ZMod m × ZMod m))}
    {ζ : History (ZMod m × ZMod m) Bool} (h0 : ∀ i, ζ 0 i = true)
    (hstep : ∀ t i, (t, i) ∉ Θ → necStepTorus m (ζ t) i = true → ζ (t + 1) i = true)
    {t : ℕ} {i : ℤ × ℤ} (h : ζ (t + 1) (torusProj m i) = false) :
    (∃ n, 1 ≤ n ∧ ∃ F ∈ Cand n (t, i), F ∈ treeCand (n-1) (t, i) ∧
      Set.InjOn (ptProj m) ↑F ∧ ∀ p ∈ F, ptProj m p ∈ Θ) ∨
    (∃ G ∈ blockFamily m (t + m) ((m + 11) / 12), Set.InjOn (ptProj m) ↑G ∧
      ∀ p ∈ G, ptProj m p ∈ Θ) := by
  -- lift to `ℤ²`
  have hstep' : ∀ s j, (s, j) ∉ {p : Pt | ptProj m p ∈ Θ} →
      necStep (fun j => ζ s (torusProj m j)) j = true → ζ (s + 1) (torusProj m j) = true := by
    intro s j hj hn
    rw [necStep_lift] at hn
    exact hstep s (torusProj m j) hj hn
  obtain ⟨n, hn, F, hF, htree, hΘ, ht, hs⟩ :=
    nec_exists_thermal_set_spread (ζ := fun s j => ζ s (torusProj m j))
      (fun j => h0 _) hstep' (t := t) (i := i) h
  by_cases hsmall : 4 * (n - 1) < m
  · exact Or.inl ⟨n, hn, F, hF, htree, hs.injOn_ptProj hsmall, hΘ⟩
  · right
    push Not at hsmall
    obtain ⟨⟨T, hT, hFT⟩, hcard⟩ := mem_Cand.1 hF
    obtain ⟨a, U, hU, hblk⟩ := exists_block (L := m - 1) (by omega) _ hT F hFT
    have hk : (m + 11) / 12 ≤ (F ∩ U).card := by
      have := block_size_arith (f := n - 1) hm hsmall
        (by rw [hcard] at hblk; rwa [Nat.sub_add_cancel hn])
      omega
    obtain ⟨G, hGsub, hGcard⟩ := Finset.exists_subset_card_eq hk
    obtain ⟨g, hg⟩ : G.Nonempty := by
      rw [← Finset.card_pos, hGcard]
      omega
    have hgF : g ∈ F := (Finset.mem_inter.1 (hGsub hg)).1
    have hgU : g ∈ U := (Finset.mem_inter.1 (hGsub hg)).2
    have hat : a.1 < t + m := by
      obtain ⟨h1, -, -⟩ := reach_spread hU a (self_mem_of_mem_reach hU) g hgU
      have := ht g hgF
      omega
    have hm0 : (0 : ℤ) < m := by exact_mod_cast (by omega : 0 < m)
    have hsx : (shiftPt (-(m * (a.2.1 / m))) (-(m * (a.2.2 / m))) a).2.1 = a.2.1 % m := by
      simp only [shiftPt]
      rw [Int.emod_def]
      ring
    have hsy : (shiftPt (-(m * (a.2.1 / m))) (-(m * (a.2.2 / m))) a).2.2 = a.2.2 % m := by
      simp only [shiftPt]
      rw [Int.emod_def]
      ring
    have hU' := reach_shiftPt (-(m * (a.2.1 / m))) (-(m * (a.2.2 / m))) hU
    have hGU : G.image (shiftPt (-(m * (a.2.1 / m))) (-(m * (a.2.2 / m)))) ⊆
        U.image (shiftPt (-(m * (a.2.1 / m))) (-(m * (a.2.2 / m)))) :=
      Finset.image_subset_image fun x hx => (Finset.mem_inter.1 (hGsub hx)).2
    refine ⟨G.image (shiftPt (-(m * (a.2.1 / m))) (-(m * (a.2.2 / m)))), ?_, ?_, ?_⟩
    · refine mem_blockFamily_of (a := shiftPt (-(m * (a.2.1 / m))) (-(m * (a.2.2 / m))) a)
        hat ?_ ?_ ?_ ?_ hU' hGU ?_
      · rw [hsx]
        exact Int.emod_nonneg _ hm0.ne'
      · rw [hsx]
        exact Int.emod_lt_of_pos _ hm0
      · rw [hsy]
        exact Int.emod_nonneg _ hm0.ne'
      · rw [hsy]
        exact Int.emod_lt_of_pos _ hm0
      · rw [Finset.card_image_of_injective _ (shiftPt_injective _ _), hGcard]
    · refine ((reach_spread hU').subset ?_).injOn_ptProj (by omega)
      exact_mod_cast hGU
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      rw [ptProj_shiftPt]
      exact hΘ q (Finset.mem_inter.1 (hGsub hq)).1

end Toom

open Toom

/-! ## The probabilistic statement -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The product bound for the images of a set of points of `ℤ²`, on the event that the
projection to the torus is injective on it. -/
theorem measure_torus_event_le (m : ℕ) (P : Measure Ω) (Θ : Ω → Set (ℕ × (ZMod m × ZMod m)))
    {ε : ℝ≥0∞}
    (hΘ : ∀ A : Finset (ℕ × (ZMod m × ZMod m)), P {ω | ∀ p ∈ A, p ∈ Θ ω} ≤ ε ^ A.card)
    (G : Finset Pt) :
    P {ω | Set.InjOn (ptProj m) ↑G ∧ ∀ p ∈ G, ptProj m p ∈ Θ ω} ≤ ε ^ G.card := by
  by_cases hinj : Set.InjOn (ptProj m) ↑G
  · calc P {ω | Set.InjOn (ptProj m) ↑G ∧ ∀ p ∈ G, ptProj m p ∈ Θ ω}
        ≤ P {ω | ∀ q ∈ G.image (ptProj m), q ∈ Θ ω} := by
          refine measure_mono fun ω hω q hq => ?_
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
          exact hω.2 p hp
      _ ≤ ε ^ (G.image (ptProj m)).card := hΘ _
      _ = ε ^ G.card := by rw [Finset.card_image_of_injOn hinj]
  · have : {ω | Set.InjOn (ptProj m) ↑G ∧ ∀ p ∈ G, ptProj m p ∈ Θ ω} = ∅ := by
      ext ω
      simp [hinj]
    rw [this, measure_empty]
    exact zero_le

/-- The separator event is common to all roots at one time. -/
def torusBlockEvent {m : ℕ} (Θ : Ω → Set (ℕ × (ZMod m × ZMod m))) (t : ℕ) : Set Ω :=
  ⋃ G ∈ blockFamily m (t + m) ((m + 11) / 12),
    {ω | Set.InjOn (ptProj m) ↑G ∧ ∀ p ∈ G, ptProj m p ∈ Θ ω}

theorem measure_torusBlockEvent_le {m : ℕ} (hm : 2 ≤ m) (P : Measure Ω)
    (Θ : Ω → Set (ℕ × (ZMod m × ZMod m))) {ε : ℝ≥0∞}
    (hΘ : ∀ A : Finset (ℕ × (ZMod m × ZMod m)), P {ω | ∀ p ∈ A, p ∈ Θ ω} ≤ ε ^ A.card)
    (t : ℕ) : P (torusBlockEvent Θ t) ≤
      ((t + m) * (m * m) * (13 ^ (m - 1) * 2 ^ m) : ℕ) * ε ^ ((m + 11) / 12) := by
  calc P (torusBlockEvent Θ t) ≤ ∑ G ∈ blockFamily m (t + m) ((m + 11) / 12), P {ω | Set.InjOn (ptProj m) ↑G ∧ ∀ p ∈ G, ptProj m p ∈ Θ ω} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _G ∈ blockFamily m (t + m) ((m + 11) / 12), ε ^ ((m + 11) / 12) := by
          refine Finset.sum_le_sum fun G hG => ?_
          have := measure_torus_event_le m P Θ hΘ G
          rwa [card_of_mem_blockFamily hG] at this
      _ = (blockFamily m (t + m) ((m + 11) / 12)).card * ε ^ ((m + 11) / 12) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          gcongr
          exact_mod_cast card_blockFamily_le m (t + m) _ (by omega)

/-- **Peierls sum on the torus.** -/
theorem measure_defect_torus_succ_le {m : ℕ} (hm : 2 ≤ m) (P : Measure Ω)
    (Θ : Ω → Set (ℕ × (ZMod m × ZMod m))) (ζ : Ω → History (ZMod m × ZMod m) Bool)
    {ε : ℝ≥0∞}
    (hΘ : ∀ A : Finset (ℕ × (ZMod m × ZMod m)), P {ω | ∀ p ∈ A, p ∈ Θ ω} ≤ ε ^ A.card)
    (h0 : ∀ᵐ ω ∂P, ζ ω 0 = fun _ => true)
    (hstep : ∀ᵐ ω ∂P, ∀ (t : ℕ) (i : ZMod m × ZMod m),
      (t, i) ∉ Θ ω → necStepTorus m (ζ ω t) i = true → ζ ω (t + 1) i = true)
    (t : ℕ) (i : ZMod m × ZMod m) :
    P {ω | ζ ω (t + 1) i = false} ≤
      ∑' n : ℕ, 2 * 104 ^ (4 * n) * ε ^ (n + 1) +
        ((t + m) * (m * m) * (13 ^ (m - 1) * 2 ^ m) : ℕ) * ε ^ ((m + 11) / 12) := by
  obtain ⟨x, hx⟩ := ZMod.intCast_surjective (n := m) i.1
  obtain ⟨y, hy⟩ := ZMod.intCast_surjective (n := m) i.2
  have hi : torusProj m (x, y) = i := Prod.ext hx hy
  let Ev : Finset Pt → Set Ω := fun G =>
    {ω | Set.InjOn (ptProj m) ↑G ∧ ∀ p ∈ G, ptProj m p ∈ Θ ω}
  let U₁ : ℕ → Set Ω := fun n => ⋃ F ∈ treeCand n (t, (x, y)), Ev F
  let U₂ := torusBlockEvent Θ t
  have hsub : P {ω | ζ ω (t + 1) i = false} ≤ P ((⋃ n, U₁ n) ∪ U₂) := by
    refine measure_mono_ae ?_
    filter_upwards [h0, hstep] with ω hω hs
    intro hf
    have hf' : ζ ω (t + 1) (torusProj m (x, y)) = false := by
      rw [hi]
      exact hf
    rcases torus_defect_explained hm (fun j => congrFun hω j) hs hf' with
      ⟨n, hn, F, _, hF, hinj, hF'⟩ | ⟨G, hG, hinj, hG'⟩
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact Or.inl (Set.mem_iUnion.2 ⟨k, Set.mem_iUnion₂.2 ⟨F, hF, hinj, hF'⟩⟩)
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨G, hG, hinj, hG'⟩)
  refine hsub.trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · calc P (⋃ n, U₁ n) ≤ ∑' n, P (U₁ n) := measure_iUnion_le U₁
      _ ≤ ∑' n : ℕ, 2 * 104 ^ (4 * n) * ε ^ (n + 1) := by
        refine tsum_le_tsum fun n => ?_
        calc P (U₁ n) ≤ ∑ F ∈ treeCand n (t, (x, y)), P (Ev F) :=
              measure_biUnion_finset_le _ _
          _ ≤ ∑ _F ∈ treeCand n (t, (x, y)), ε ^ (n + 1) := by
              refine Finset.sum_le_sum fun F hF => ?_
              have := measure_torus_event_le m P Θ hΘ F
              rwa [treeCand_card hF] at this
          _ = (treeCand n (t, (x, y))).card * ε ^ (n + 1) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * 104 ^ (4 * n) * ε ^ (n + 1) := by
              gcongr
              have := card_treeCand_le n (t, (x, y))
              rw [← pow_mul] at this
              exact_mod_cast this
  · exact measure_torusBlockEvent_le hm P Θ hΘ t

/-- At time `0` there are almost surely no defects. -/
theorem measure_defect_torus_zero {m : ℕ} (P : Measure Ω)
    (ζ : Ω → History (ZMod m × ZMod m) Bool) (h0 : ∀ᵐ ω ∂P, ζ ω 0 = fun _ => true)
    (i : ZMod m × ZMod m) : P {ω | ζ ω 0 i = false} = 0 := by
  refine measure_mono_null_ae ?_ (measure_empty (μ := P))
  filter_upwards [h0] with ω hω
  intro hf
  have hf' : ζ ω 0 i = false := hf
  rw [hω] at hf'
  exact absurd hf' (by simp)

/-- **Toom's theorem on the torus, `ℝ≥0∞` form.** -/
theorem toom_nec_torus_ennreal {m : ℕ} (hm : 2 ≤ m) (P : Measure Ω)
    (Θ : Ω → Set (ℕ × (ZMod m × ZMod m))) (ζ : Ω → History (ZMod m × ZMod m) Bool)
    {ε : ℝ≥0∞} (hε : 104 ^ 4 * ε ≤ 2⁻¹)
    (hΘ : ∀ A : Finset (ℕ × (ZMod m × ZMod m)), P {ω | ∀ p ∈ A, p ∈ Θ ω} ≤ ε ^ A.card)
    (h0 : ∀ᵐ ω ∂P, ζ ω 0 = fun _ => true)
    (hstep : ∀ᵐ ω ∂P, ∀ (t : ℕ) (i : ZMod m × ZMod m),
      (t, i) ∉ Θ ω → necStepTorus m (ζ ω t) i = true → ζ ω (t + 1) i = true)
    (t : ℕ) (i : ZMod m × ZMod m) :
    P {ω | ζ ω (t + 1) i = false} ≤
      4 * ε + ((t + m) * (m * m) * (13 ^ (m - 1) * 2 ^ m) : ℕ) * ε ^ ((m + 11) / 12) :=
  (measure_defect_torus_succ_le hm P Θ ζ hΘ h0 hstep t i).trans
    (add_le_add_left (peierls_sum_le_of_count hε) _)

/-- **Toom's theorem for NEC majority on the torus `(ℤ/m)²`, domination form, explicit
constants.** Let `m ≥ 2`, `0 ≤ ε < 1 / (2 · 104 ^ 4)`, `P` a measure on `Ω`, `Θ ω` a random set
of torus updates and `ζ ω` a random field of marks on `ℕ × (ℤ/m)²`. Assume

1. *product bound for `Θ`:* for every finite set `A` of torus updates,
   `P {ω | A ⊆ Θ ω} ≤ ε ^ |A|`;
2. *ordered start:* almost surely `ζ ω 0` is all-`true`;
3. *off `Θ`, a site with two good inputs is written good:* almost surely, for all `t`, `i`, if
   `(t, i) ∉ Θ ω` and `necStepTorus m (ζ ω t) i = true`, then `ζ ω (t + 1) i = true`.

Then for every time `t` and site `i`,
`P {ω | ζ ω t i = false} ≤ 4 ε + 2 (t + m - 1) m² · 26 ^ (m - 1) · ε ^ ⌈m / 12⌉`
(`⌈m / 12⌉ = (m + 11) / 12` in `ℕ`). -/
theorem toom_nec_torus_defects_dominated (m : ℕ) (hm : 2 ≤ m) (P : Measure Ω)
    (Θ : Ω → Set (ℕ × (ZMod m × ZMod m))) (ζ : Ω → History (ZMod m × ZMod m) Bool) :
    ∀ ε : ℝ, 0 ≤ ε → ε < 1 / (2 * 104 ^ 4) →
      (∀ A : Finset (ℕ × (ZMod m × ZMod m)),
        P {ω | ∀ p ∈ A, p ∈ Θ ω} ≤ ENNReal.ofReal ε ^ A.card) →
      (∀ᵐ ω ∂P, ζ ω 0 = fun _ => true) →
      (∀ᵐ ω ∂P, ∀ (t : ℕ) (i : ZMod m × ZMod m),
        (t, i) ∉ Θ ω → necStepTorus m (ζ ω t) i = true → ζ ω (t + 1) i = true) →
      ∀ (t : ℕ) (i : ZMod m × ZMod m), P {ω | ζ ω t i = false} ≤
        ENNReal.ofReal (4 * ε +
          2 * ((t : ℝ) + m - 1) * m ^ 2 * 26 ^ (m - 1) * ε ^ ((m + 11) / 12)) := by
  intro ε hε0 hε hΘ h0 hstep t i
  have hε' : (104 : ℝ≥0∞) ^ 4 * ENNReal.ofReal ε ≤ 2⁻¹ := by
    have e1 : (104 : ℝ≥0∞) ^ 4 * ENNReal.ofReal ε = ENNReal.ofReal (104 ^ 4 * ε) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
      norm_num
    have e2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    rw [e1, e2]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [lt_div_iff₀ (by positivity)] at hε
    linarith
  cases t with
  | zero =>
    rw [measure_defect_torus_zero P ζ h0 i]
    exact zero_le
  | succ s =>
    refine (toom_nec_torus_ennreal hm P Θ ζ hε' hΘ h0 hstep s i).trans (le_of_eq ?_)
    have hN : (2 * (((s + 1 : ℕ) : ℝ) + m - 1) * m ^ 2 * 26 ^ (m - 1) : ℝ) =
        (((s + m) * (m * m) * (13 ^ (m - 1) * 2 ^ m) : ℕ) : ℝ) := by
      obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      push_cast
      rw [show (26 : ℝ) ^ M = 2 ^ M * 13 ^ M by rw [← mul_pow]; norm_num]
      ring
    rw [hN, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_pow hε0]

/-- **Toom's theorem on the torus, in the form `C₁ ε + poly(t, m) (C₂ ε ^ c) ^ (m - k)`**, with
`C₁ = 4`, `C₂ = 26`, `c = 1/12`, `k = 1` and `poly(t, m) = 2 (t + m - 1) m²`. -/
theorem toom_nec_torus_defects_dominated_rpow (m : ℕ) (hm : 2 ≤ m) (P : Measure Ω)
    (Θ : Ω → Set (ℕ × (ZMod m × ZMod m))) (ζ : Ω → History (ZMod m × ZMod m) Bool) :
    ∀ ε : ℝ, 0 ≤ ε → ε < 1 / (2 * 104 ^ 4) →
      (∀ A : Finset (ℕ × (ZMod m × ZMod m)),
        P {ω | ∀ p ∈ A, p ∈ Θ ω} ≤ ENNReal.ofReal ε ^ A.card) →
      (∀ᵐ ω ∂P, ζ ω 0 = fun _ => true) →
      (∀ᵐ ω ∂P, ∀ (t : ℕ) (i : ZMod m × ZMod m),
        (t, i) ∉ Θ ω → necStepTorus m (ζ ω t) i = true → ζ ω (t + 1) i = true) →
      ∀ (t : ℕ) (i : ZMod m × ZMod m), P {ω | ζ ω t i = false} ≤
        ENNReal.ofReal (4 * ε +
          2 * ((t : ℝ) + m - 1) * m ^ 2 * (26 * ε ^ (1 / 12 : ℝ)) ^ (m - 1)) := by
  intro ε hε0 hε hΘ h0 hstep t i
  refine (toom_nec_torus_defects_dominated m hm P Θ ζ ε hε0 hε hΘ h0 hstep t i).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hε1 : ε ≤ 1 := by
    have : (1 : ℝ) / (2 * 104 ^ 4) ≤ 1 := by norm_num
    linarith
  have key : (26 : ℝ) ^ (m - 1) * ε ^ ((m + 11) / 12) ≤ (26 * ε ^ (1 / 12 : ℝ)) ^ (m - 1) := by
    rw [mul_pow]
    gcongr
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hε0]
    refine Real.rpow_le_rpow_of_exponent_ge' hε0 hε1 (by positivity) ?_
    have h12 : ((m - 1 : ℕ) : ℝ) ≤ 12 * (((m + 11) / 12 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m - 1 ≤ 12 * ((m + 11) / 12))
    linarith
  have hcoef : 0 ≤ 2 * ((t : ℝ) + m - 1) * m ^ 2 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have : 0 ≤ (t : ℝ) + m - 1 := by linarith
    positivity
  rw [mul_assoc (2 * ((t : ℝ) + m - 1) * m ^ 2)]
  exact add_le_add_right (mul_le_mul_of_nonneg_left key hcoef) _

/-- **The form used by the manuscripts.** For `m ≥ 4`, `0 ≤ ε < 1 / (2 · 104 ^ 4)` and every
time `h ≥ 0`, `P {ω | ζ ω h i = false} ≤ 50 ε + 48 · 288³ · h · m² · (288 ε ^ (1/12)) ^ (m - 4)`
(the bound of the manuscript's proposition "Toom's rule on the torus with product-bounded
errors", there stated for `ε < 1 / (32 · 12 ^ 8)` and `m ≥ 13`; here it is derived from
`toom_nec_torus_defects_dominated_rpow`, which gives a larger parameter range). -/
theorem toom_nec_torus_manuscript_form (m : ℕ) (hm : 4 ≤ m) (P : Measure Ω)
    (Θ : Ω → Set (ℕ × (ZMod m × ZMod m))) (ζ : Ω → History (ZMod m × ZMod m) Bool) :
    ∀ ε : ℝ, 0 ≤ ε → ε < 1 / (2 * 104 ^ 4) →
      (∀ A : Finset (ℕ × (ZMod m × ZMod m)),
        P {ω | ∀ p ∈ A, p ∈ Θ ω} ≤ ENNReal.ofReal ε ^ A.card) →
      (∀ᵐ ω ∂P, ζ ω 0 = fun _ => true) →
      (∀ᵐ ω ∂P, ∀ (t : ℕ) (i : ZMod m × ZMod m),
        (t, i) ∉ Θ ω → necStepTorus m (ζ ω t) i = true → ζ ω (t + 1) i = true) →
      ∀ (h : ℕ) (i : ZMod m × ZMod m), P {ω | ζ ω h i = false} ≤
        ENNReal.ofReal
          (50 * ε + 48 * 288 ^ 3 * h * m ^ 2 * (288 * ε ^ (1 / 12 : ℝ)) ^ (m - 4)) := by
  intro ε hε0 hε hΘ h0 hstep h i
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · rw [measure_defect_torus_zero P ζ h0 i]
    exact zero_le
  refine (toom_nec_torus_defects_dominated_rpow m (by omega) P Θ ζ ε hε0 hε hΘ h0 hstep h
    i).trans (ENNReal.ofReal_le_ofReal ?_)
  have hε1 : ε ≤ 1 := by
    have : (1 : ℝ) / (2 * 104 ^ 4) ≤ 1 := by norm_num
    linarith
  have hu0 : 0 ≤ ε ^ (1 / 12 : ℝ) := Real.rpow_nonneg hε0 _
  have hu1 : ε ^ (1 / 12 : ℝ) ≤ 1 := Real.rpow_le_one hε0 hε1 (by norm_num)
  set u := ε ^ (1 / 12 : ℝ)
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 4 := ⟨m - 4, by omega⟩
  rw [show M + 4 - 1 = M + 3 by omega, show M + 4 - 4 = M by omega]
  push_cast
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hM : (M : ℝ) + 4 ≤ 4 * 2 ^ M := by
    have : ((M + 1 : ℕ) : ℝ) ≤ ((2 ^ M : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
    push_cast at this
    linarith
  have hT : (h : ℝ) + (M + 4) - 1 ≤ h * (M + 4) := by
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    nlinarith
  have hpow : (26 * u) ^ (M + 3) ≤ 26 ^ 3 * 26 ^ M * u ^ M := by
    rw [mul_pow, pow_add, pow_add u]
    have h3 : u ^ 3 ≤ 1 := pow_le_one₀ hu0 hu1
    have : 0 ≤ (26 : ℝ) ^ M * 26 ^ 3 * u ^ M := by positivity
    nlinarith
  have h52 : (2 : ℝ) ^ M * 26 ^ M ≤ 288 ^ M := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) M
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  calc 4 * ε + 2 * ((h : ℝ) + (M + 4) - 1) * (M + 4) ^ 2 * (26 * u) ^ (M + 3)
      ≤ 50 * ε + 2 * (h * (M + 4)) * (M + 4) ^ 2 * (26 ^ 3 * 26 ^ M * u ^ M) := by
        gcongr
        norm_num
    _ ≤ 50 * ε + 2 * (h * (4 * 2 ^ M)) * (M + 4) ^ 2 * (26 ^ 3 * 26 ^ M * u ^ M) := by
        gcongr
    _ = 50 * ε + 8 * 26 ^ 3 * h * (M + 4) ^ 2 * (2 ^ M * 26 ^ M) * u ^ M := by ring
    _ ≤ 50 * ε + 8 * 26 ^ 3 * h * (M + 4) ^ 2 * 288 ^ M * u ^ M := by gcongr
    _ ≤ 50 * ε + 48 * 288 ^ 3 * h * (M + 4) ^ 2 * 288 ^ M * u ^ M := by
        gcongr <;> norm_num
    _ = 50 * ε + 48 * 288 ^ 3 * h * (M + 4) ^ 2 * (288 * u) ^ M := by rw [mul_pow]; ring

/-- Gács's numerical finite-volume estimate for a single layer, with an arbitrary
thermal set and the larger range of the rooted count. -/
theorem toom_nec_torus_gacs_form (m : ℕ) (hm : 2 ≤ m) (P : Measure Ω)
    (Θ : Ω → Set (ℕ × (ZMod m × ZMod m))) (ζ : Ω → History (ZMod m × ZMod m) Bool) :
    ∀ ε : ℝ, 0 ≤ ε → ε < 1 / (2 * 104 ^ 4) →
      (∀ A : Finset (ℕ × (ZMod m × ZMod m)),
        P {ω | ∀ p ∈ A, p ∈ Θ ω} ≤ ENNReal.ofReal ε ^ A.card) →
      (∀ᵐ ω ∂P, ζ ω 0 = fun _ => true) →
      (∀ᵐ ω ∂P, ∀ (t : ℕ) (i : ZMod m × ZMod m),
        (t, i) ∉ Θ ω → necStepTorus m (ζ ω t) i = true → ζ ω (t + 1) i = true) →
      ∀ (t : ℕ) (i : ZMod m × ZMod m), P {ω | ζ ω t i = false} ≤
        ENNReal.ofReal (48 * ε + 24 * t * m ^ 2 * (288 * ε ^ (1 / 12 : ℝ)) ^ m) := by
  intro ε hε0 hε hΘ h0 hstep t i
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [measure_defect_torus_zero P ζ h0 i]
    exact zero_le
  refine (toom_nec_torus_defects_dominated m hm P Θ ζ ε hε0 hε hΘ h0 hstep t i).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hε1 : ε ≤ 1 := hε.le.trans (by norm_num)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hT : (t : ℝ) + m - 1 ≤ t * m := by nlinarith
  have hM : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  have h26 : (26 : ℝ) ^ (m-1) ≤ 26 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
  have hx : ε ^ ((m + 11) / 12) ≤ (ε ^ (1 / 12 : ℝ)) ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hε0]
    refine Real.rpow_le_rpow_of_exponent_ge' hε0 hε1 (by positivity) ?_
    have : (m : ℝ) ≤ 12 * (((m + 11) / 12 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m ≤ 12 * ((m + 11) / 12))
    linarith
  rw [mul_pow (288 : ℝ), ← mul_assoc (24 * (t : ℝ) * m ^ 2)]
  refine add_le_add (by gcongr; norm_num) ?_
  calc 2 * ((t : ℝ) + m - 1) * m ^ 2 * 26 ^ (m - 1) * ε ^ ((m + 11) / 12)
      ≤ 24 * (t * (2 : ℝ) ^ m) * m ^ 2 * 26 ^ m * (ε ^ (1 / 12 : ℝ)) ^ m := by
        have : (t : ℝ) + m - 1 ≤ t * (2 : ℝ) ^ m := hT.trans (by gcongr)
        have hpos : 0 ≤ (t : ℝ) + m - 1 := by linarith
        gcongr; norm_num
    _ = 24 * t * (m : ℝ) ^ 2 * (2 * 26 : ℝ) ^ m * (ε ^ (1 / 12 : ℝ)) ^ m := by
        rw [mul_pow (2 : ℝ)]
        ring
    _ ≤ 24 * t * (m : ℝ) ^ 2 * 288 ^ m * (ε ^ (1 / 12 : ℝ)) ^ m := by
        gcongr; norm_num

end Gacs
