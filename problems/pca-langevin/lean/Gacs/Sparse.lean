import Mathlib

/-!
# Sparse sets of space-time points (Gács 1986, Section 4)

Definitions of P. Gács, *Reliable computation with cellular automata*, J. Comput. System Sci. 32
(1986), Section 4 ("The sparsity of errors"), with points `(time, space) : ℤ × ℤ`, and the
deterministic part of the proof of his Lemma 4.1 in the corrected form of the manuscript
(`problems/pca-langevin/manuscript`, section "The sparsity lemma"; its facts (S1)–(S3)):

* `Sparse.mono` (S1), `exists_tile_of_window` (S2)(a), `tile_disjoint_of_fst`/`_snd` ((S2)(b), in the
  direction used), `tile_index_mem` ((S2)(d), as index bounds), `sparse_of_tiles` (S3);
* `exists_disjoint_bad_tiles` (**Lemma 1**): a set that is not `(k+1)`-sparse is not `k`-sparse
  on two disjoint `k`-tiles.

Parameters: `T P w : ℕ` (time period, block length, window factor). Positivity is assumed only
in the lemmas that need it.
-/

namespace Gacs

/-- Translate of a set by an integer vector: `z + A`. Gács: "a copy of `A`". -/
def translate (z : ℤ × ℤ) (A : Set (ℤ × ℤ)) : Set (ℤ × ℤ) := {x | x - z ∈ A}

/-- `J` is a copy (integer translate) of `A`. -/
def IsCopy (A J : Set (ℤ × ℤ)) : Prop := ∃ z : ℤ × ℤ, J = translate z A

theorem translate_zero (A : Set (ℤ × ℤ)) : translate 0 A = A := by
  ext x
  simp [translate]

theorem isCopy_self (A : Set (ℤ × ℤ)) : IsCopy A A := ⟨0, (translate_zero A).symm⟩

section

variable (T P w : ℕ)

/-- `box c k = c V_k = [0, c·T^k) × [0, c·P^k)`, time first. -/
def box (c k : ℕ) : Set (ℤ × ℤ) :=
  {x | 0 ≤ x.1 ∧ x.1 < (c : ℤ) * (T : ℤ) ^ k ∧ 0 ≤ x.2 ∧ x.2 < (c : ℤ) * (P : ℤ) ^ k}

/-- A `k`-window is a copy of `w V_k`. -/
def IsWindow (k : ℕ) (I : Set (ℤ × ℤ)) : Prop := IsCopy (box T P w k) I

/-- **`k`-sparsity** (Gács 1986, Section 4): "A set is 0-sparse if it is empty. A set `E` is
`k`-sparse, if for every `k`-window `I` there is a copy `J` of `3w V_{k-1}` such that
`E ∩ I \ J` is `(k-1)`-sparse." -/
def Sparse : ℕ → Set (ℤ × ℤ) → Prop
  | 0, E => E = ∅
  | k + 1, E => ∀ I, IsWindow T P w (k + 1) I →
      ∃ J, IsCopy (box T P (3 * w) k) J ∧ Sparse k ((E ∩ I) \ J)

/-- The time side `w·T^k` of a `k`-window. -/
def tUnit (k : ℕ) : ℤ := (w : ℤ) * (T : ℤ) ^ k

/-- The space side `w·P^k` of a `k`-window. -/
def sUnit (k : ℕ) : ℤ := (w : ℤ) * (P : ℤ) ^ k

/-- The `k`-tile of index `(i, j)`: the copy `(i·wT^k, j·wP^k) + 2w V_k`. Tiles are a device of
the proof (the elements of the four partitions in steps 3 and 4 of Gács's proof). -/
def Tile (k : ℕ) (i j : ℤ) : Set (ℤ × ℤ) :=
  translate (i * tUnit T w k, j * sUnit P w k) (box T P (2 * w) k)

variable {T P w}

theorem sparse_zero {E : Set (ℤ × ℤ)} : Sparse T P w 0 E ↔ E = ∅ := Iff.rfl

theorem sparse_succ {k : ℕ} {E : Set (ℤ × ℤ)} :
    Sparse T P w (k + 1) E ↔ ∀ I, IsWindow T P w (k + 1) I →
      ∃ J, IsCopy (box T P (3 * w) k) J ∧ Sparse T P w k ((E ∩ I) \ J) := Iff.rfl

theorem tUnit_nonneg (k : ℕ) : 0 ≤ tUnit T w k := by
  unfold tUnit
  positivity

theorem sUnit_nonneg (k : ℕ) : 0 ≤ sUnit P w k := by
  unfold sUnit
  positivity

theorem tUnit_pos (hT : 0 < T) (hw : 0 < w) (k : ℕ) : 0 < tUnit T w k := by
  unfold tUnit
  positivity

theorem sUnit_pos (hP : 0 < P) (hw : 0 < w) (k : ℕ) : 0 < sUnit P w k := by
  unfold sUnit
  positivity

theorem tUnit_succ (k : ℕ) : tUnit T w (k + 1) = T * tUnit T w k := by
  unfold tUnit
  ring

theorem sUnit_succ (k : ℕ) : sUnit P w (k + 1) = P * sUnit P w k := by
  unfold sUnit
  ring

theorem translate_box (z : ℤ × ℤ) (c k : ℕ) :
    translate z (box T P c k) =
      {x | z.1 ≤ x.1 ∧ x.1 < z.1 + (c : ℤ) * (T : ℤ) ^ k ∧
        z.2 ≤ x.2 ∧ x.2 < z.2 + (c : ℤ) * (P : ℤ) ^ k} := by
  ext x
  simp only [translate, box, Set.mem_ofPred_eq, Prod.fst_sub, Prod.snd_sub]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- A `k`-window is a rectangle `[a, a + wT^k) × [b, b + wP^k)`. -/
theorem isWindow_iff {k : ℕ} {I : Set (ℤ × ℤ)} :
    IsWindow T P w k I ↔ ∃ a b : ℤ, I =
      {x | a ≤ x.1 ∧ x.1 < a + tUnit T w k ∧ b ≤ x.2 ∧ x.2 < b + sUnit P w k} := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z.1, z.2, translate_box z w k⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨(a, b), (translate_box (a, b) w k).symm⟩

/-- The rectangle `[a, a + 3wT^k) × [b, b + 3wP^k)` is a copy of `3w V_k`. -/
theorem isCopy_box3 (k : ℕ) (a b : ℤ) :
    IsCopy (box T P (3 * w) k)
      {x | a ≤ x.1 ∧ x.1 < a + 3 * tUnit T w k ∧ b ≤ x.2 ∧ x.2 < b + 3 * sUnit P w k} := by
  refine ⟨(a, b), ?_⟩
  rw [translate_box]
  ext x
  simp only [Set.mem_ofPred_eq, tUnit, sUnit]
  push_cast
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- A `k`-tile of index `(i, j)` is the rectangle `[i·u, (i+2)·u) × [j·v, (j+2)·v)` with
`u = wT^k`, `v = wP^k`. -/
theorem mem_Tile {k : ℕ} {i j : ℤ} {x : ℤ × ℤ} :
    x ∈ Tile T P w k i j ↔ i * tUnit T w k ≤ x.1 ∧ x.1 < (i + 2) * tUnit T w k ∧
      j * sUnit P w k ≤ x.2 ∧ x.2 < (j + 2) * sUnit P w k := by
  simp only [Tile, translate_box, Set.mem_ofPred_eq, tUnit, sUnit]
  push_cast
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ## (S1) Monotonicity -/

/-- **(S1)** A subset of a `k`-sparse set is `k`-sparse. -/
theorem Sparse.mono {k : ℕ} {E E' : Set (ℤ × ℤ)} (hsub : E' ⊆ E) (h : Sparse T P w k E) :
    Sparse T P w k E' := by
  induction k generalizing E E' with
  | zero => exact Set.eq_empty_of_subset hsub h
  | succ k ih =>
    intro I hI
    obtain ⟨J, hJ, hs⟩ := h I hI
    exact ⟨J, hJ, ih (Set.sdiff_subset_sdiff_left (Set.inter_subset_inter_left _ hsub)) hs⟩

/-- The empty set is `k`-sparse for every `k`. -/
theorem sparse_empty (k : ℕ) : Sparse T P w k ∅ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    intro I _
    refine ⟨_, isCopy_self _, ?_⟩
    rw [Set.empty_inter, Set.empty_sdiff]
    exact ih

/-- A `k`-sparse set is `(k+1)`-sparse. -/
theorem Sparse.succ {k : ℕ} {E : Set (ℤ × ℤ)} (h : Sparse T P w k E) :
    Sparse T P w (k + 1) E := fun _ _ =>
  ⟨_, isCopy_self _, h.mono (Set.sdiff_subset.trans Set.inter_subset_left)⟩

/-! ## (S2) Tiles -/

theorem ediv_window {u a x : ℤ} (hu : 0 < u) (h1 : a ≤ x) (h2 : x < a + u) :
    a / u * u ≤ x ∧ x < (a / u + 2) * u := by
  have h3 : a / u * u ≤ a := Int.ediv_mul_le a hu.ne'
  have h4 : a < (a / u + 1) * u := Int.lt_ediv_add_one_mul_self a hu
  constructor <;> linarith

/-- **(S2)(a)** Every `k`-window lies in a `k`-tile. -/
theorem exists_tile_of_window (hT : 0 < T) (hP : 0 < P) (hw : 0 < w) {k : ℕ}
    {I : Set (ℤ × ℤ)} (hI : IsWindow T P w k I) : ∃ i j : ℤ, I ⊆ Tile T P w k i j := by
  obtain ⟨a, b, rfl⟩ := isWindow_iff.1 hI
  refine ⟨a / tUnit T w k, b / sUnit P w k, ?_⟩
  rintro x ⟨h1, h2, h3, h4⟩
  have ht := ediv_window (tUnit_pos hT hw k) h1 h2
  have hs := ediv_window (sUnit_pos hP hw k) h3 h4
  exact mem_Tile.2 ⟨ht.1, ht.2, hs.1, hs.2⟩

/-- Every point lies in a `k`-tile. -/
theorem exists_tile_of_point (hT : 0 < T) (hP : 0 < P) (hw : 0 < w) (k : ℕ) (x : ℤ × ℤ) :
    ∃ i j : ℤ, x ∈ Tile T P w k i j := by
  have ht := ediv_window (tUnit_pos hT hw k) (le_refl x.1) (by linarith [tUnit_pos hT hw k])
  have hs := ediv_window (sUnit_pos hP hw k) (le_refl x.2) (by linarith [sUnit_pos hP hw k])
  exact ⟨_, _, mem_Tile.2 ⟨ht.1, ht.2, hs.1, hs.2⟩⟩

/-- **(S2)(b)**, time coordinate: `k`-tiles whose first indices differ by at least 2 are
disjoint. -/
theorem tile_disjoint_of_fst {k : ℕ} {i i' j j' : ℤ} (h : i + 2 ≤ i') :
    Disjoint (Tile T P w k i j) (Tile T P w k i' j') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  rw [mem_Tile] at hx hx'
  have := mul_le_mul_of_nonneg_right h (tUnit_nonneg (T := T) (w := w) k)
  linarith

/-- **(S2)(b)**, space coordinate. -/
theorem tile_disjoint_of_snd {k : ℕ} {i i' j j' : ℤ} (h : j + 2 ≤ j') :
    Disjoint (Tile T P w k i j) (Tile T P w k i' j') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  rw [mem_Tile] at hx hx'
  have := mul_le_mul_of_nonneg_right h (sUnit_nonneg (P := P) (w := w) k)
  linarith

/-- **(S2)(d)**, as index bounds: a `k`-tile of index `p` that meets the `(k+1)`-tile of index
`(i, j)` has `iT - 1 ≤ p.1 ≤ iT + 2T - 1` and `jP - 1 ≤ p.2 ≤ jP + 2P - 1`; there are
`(2T+1)(2P+1)` such indices. -/
theorem tile_index_mem (hT : 0 < T) (hP : 0 < P) (hw : 0 < w) {k : ℕ} {i j : ℤ} {p x : ℤ × ℤ}
    (hx : x ∈ Tile T P w k p.1 p.2) (hx' : x ∈ Tile T P w (k + 1) i j) :
    i * T - 1 ≤ p.1 ∧ p.1 ≤ i * T + 2 * T - 1 ∧ j * P - 1 ≤ p.2 ∧ p.2 ≤ j * P + 2 * P - 1 := by
  rw [mem_Tile] at hx hx'
  rw [tUnit_succ, sUnit_succ] at hx'
  obtain ⟨a1, a2, a3, a4⟩ := hx
  obtain ⟨b1, b2, b3, b4⟩ := hx'
  have hu := tUnit_pos hT hw k
  have hv := sUnit_pos hP hw k
  have e1 : i * T * tUnit T w k < (p.1 + 2) * tUnit T w k := by linarith
  have e2 : p.1 * tUnit T w k < (i * T + 2 * T) * tUnit T w k := by linarith
  have e3 : j * P * sUnit P w k < (p.2 + 2) * sUnit P w k := by linarith
  have e4 : p.2 * sUnit P w k < (j * P + 2 * P) * sUnit P w k := by linarith
  have f1 := lt_of_mul_lt_mul_right e1 hu.le
  have f2 := lt_of_mul_lt_mul_right e2 hu.le
  have f3 := lt_of_mul_lt_mul_right e3 hv.le
  have f4 := lt_of_mul_lt_mul_right e4 hv.le
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ## (S3) Sparsity is decided on tiles -/

/-- **(S3)** If `G ∩ J` is `k`-sparse for every `k`-tile `J`, then `G` is `k`-sparse. -/
theorem sparse_of_tiles (hT : 0 < T) (hP : 0 < P) (hw : 0 < w) (k : ℕ) (G : Set (ℤ × ℤ))
    (h : ∀ i j : ℤ, Sparse T P w k (G ∩ Tile T P w k i j)) : Sparse T P w k G := by
  cases k with
  | zero =>
    rw [sparse_zero, Set.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨i, j, hij⟩ := exists_tile_of_point hT hP hw 0 x
    have h0 : G ∩ Tile T P w 0 i j = ∅ := h i j
    have hmem : x ∈ G ∩ Tile T P w 0 i j := ⟨hx, hij⟩
    rw [h0] at hmem
    exact hmem
  | succ k =>
    intro I hI
    obtain ⟨i, j, hsub⟩ := exists_tile_of_window hT hP hw hI
    obtain ⟨J, hJ, hs⟩ := h i j I hI
    refine ⟨J, hJ, hs.mono ?_⟩
    rintro x ⟨⟨hxG, hxI⟩, hxJ⟩
    exact ⟨⟨⟨hxG, hsub hxI⟩, hxI⟩, hxJ⟩

/-! ## Lemma 1 -/

/-- A set of integers in which any two elements differ by at most 1 lies in `{a, a+1}`. -/
theorem exists_consecutive (Q : ℤ → Prop) (i₀ : ℤ) (h₀ : Q i₀)
    (h : ∀ i i', Q i → Q i' → i' ≤ i + 1) : ∃ a : ℤ, ∀ i, Q i → i = a ∨ i = a + 1 := by
  by_cases hm : Q (i₀ - 1)
  · refine ⟨i₀ - 1, fun i hi => ?_⟩
    have h1 := h _ _ hm hi
    have h2 := h _ _ hi hm
    have h3 := h _ _ hi h₀
    omega
  · refine ⟨i₀, fun i hi => ?_⟩
    have h1 := h _ _ h₀ hi
    have h2 := h _ _ hi h₀
    have h3 : i ≠ i₀ - 1 := fun e => hm (e ▸ hi)
    omega

/-- **Lemma 1 (two disjoint bad tiles).** If `G` is not `(k+1)`-sparse, there are two disjoint
`k`-tiles on each of which `G` is not `k`-sparse.

This replaces step 4 of the printed proof of Gács's Lemma 4.1, which takes one bad tile and
claims that every tile meeting it lies in its blow-up by the factor `3/2`; that fails for
half-open tiles. Here all bad tiles meet pairwise, so their indices take at most two consecutive
values in each coordinate and they all lie in one copy of `3w V_k`. -/
theorem exists_disjoint_bad_tiles (hT : 0 < T) (hP : 0 < P) (hw : 0 < w) (k : ℕ)
    (G : Set (ℤ × ℤ)) (hG : ¬Sparse T P w (k + 1) G) :
    ∃ p q : ℤ × ℤ, Disjoint (Tile T P w k p.1 p.2) (Tile T P w k q.1 q.2) ∧
      ¬Sparse T P w k (G ∩ Tile T P w k p.1 p.2) ∧
      ¬Sparse T P w k (G ∩ Tile T P w k q.1 q.2) := by
  by_contra hcon
  push Not at hcon
  apply hG
  -- any two bad tiles have indices within 1 of each other in both coordinates
  have hclose : ∀ p q : ℤ × ℤ, ¬Sparse T P w k (G ∩ Tile T P w k p.1 p.2) →
      ¬Sparse T P w k (G ∩ Tile T P w k q.1 q.2) → q.1 ≤ p.1 + 1 ∧ q.2 ≤ p.2 + 1 := by
    intro p q hp hq
    constructor
    · by_contra hlt
      exact hq (hcon p q (tile_disjoint_of_fst (by omega)) hp)
    · by_contra hlt
      exact hq (hcon p q (tile_disjoint_of_snd (by omega)) hp)
  by_cases hbad : ∃ p : ℤ × ℤ, ¬Sparse T P w k (G ∩ Tile T P w k p.1 p.2)
  · obtain ⟨p₀, hp₀⟩ := hbad
    obtain ⟨a, ha⟩ := exists_consecutive
      (fun i => ∃ p : ℤ × ℤ, ¬Sparse T P w k (G ∩ Tile T P w k p.1 p.2) ∧ p.1 = i) p₀.1
      ⟨p₀, hp₀, rfl⟩
      (by rintro i i' ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩; exact (hclose p q hp hq).1)
    obtain ⟨b, hb⟩ := exists_consecutive
      (fun j => ∃ p : ℤ × ℤ, ¬Sparse T P w k (G ∩ Tile T P w k p.1 p.2) ∧ p.2 = j) p₀.2
      ⟨p₀, hp₀, rfl⟩
      (by rintro j j' ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩; exact (hclose p q hp hq).2)
    -- every bad tile lies in the copy `I₁` of `3w V_k` with corner `(a·u, b·v)`
    intro I _
    refine ⟨_, isCopy_box3 k (a * tUnit T w k) (b * sUnit P w k), ?_⟩
    apply sparse_of_tiles hT hP hw
    intro i j
    by_cases hij : Sparse T P w k (G ∩ Tile T P w k i j)
    · refine hij.mono ?_
      rintro x ⟨⟨⟨hxG, _⟩, _⟩, hxt⟩
      exact ⟨hxG, hxt⟩
    · have h1 := ha i ⟨(i, j), hij, rfl⟩
      have h2 := hb j ⟨(i, j), hij, rfl⟩
      have hu := tUnit_nonneg (T := T) (w := w) k
      have hv := sUnit_nonneg (P := P) (w := w) k
      have hempty : ((G ∩ I) \ {x : ℤ × ℤ | a * tUnit T w k ≤ x.1 ∧
          x.1 < a * tUnit T w k + 3 * tUnit T w k ∧ b * sUnit P w k ≤ x.2 ∧
          x.2 < b * sUnit P w k + 3 * sUnit P w k}) ∩ Tile T P w k i j = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro x ⟨⟨_, hx⟩, hxt⟩
        apply hx
        rw [mem_Tile] at hxt
        obtain ⟨c1, c2, c3, c4⟩ := hxt
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      rw [hempty]
      exact sparse_empty k
  · push Not at hbad
    exact (sparse_of_tiles hT hP hw k G (fun i j => hbad (i, j))).succ

end

end Gacs
