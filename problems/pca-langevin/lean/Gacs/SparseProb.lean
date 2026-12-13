import Gacs.Sparse
import Gacs.Noise

/-!
# The sparsity lemma under the product bound (Gács 1986, Lemma 4.1)

For a random set `E : Ω → Set (ℤ × ℤ)` with `μ{H ⊆ E} ≤ ρ ^ |H|` for every finite `H`, and a
set `B` contained in a `k`-tile,

`μ{E ∩ B is not k-sparse} ≤ witnessCount k · ρ ^ 2^k ≤ (2/m²) · (2w²m²ρ) ^ 2^k`,

with `m = (2T+1)(2P+1)`. Following the manuscript's section "The sparsity lemma", the
induction carries a *witness family*: a finite family `M` of `2^k`-point subsets of `B` such
that every non-`k`-sparse subset of `B` contains a member of `M` (`exists_witness`). Witnesses
in disjoint tiles are disjoint, so the product bound applies to their union and no independence
is used.

No measurability is assumed: the bound is by monotonicity and finite subadditivity of `μ`, which
hold for arbitrary sets.
-/

open MeasureTheory
open scoped ENNReal

namespace Gacs

section Counting

variable (T P w : ℕ)

/-- `m = (2T+1)(2P+1)`: the number of `k`-tiles meeting a `(k+1)`-tile. -/
def tileCount : ℕ := (2 * T + 1) * (2 * P + 1)

/-- Bound on the size of the witness family of a set contained in a `k`-tile:
`N₀ = 4w²`, `N_{k+1} = C(m, 2) · N_k²`. -/
def witnessCount : ℕ → ℕ
  | 0 => 4 * w ^ 2
  | k + 1 => (tileCount T P).choose 2 * witnessCount k ^ 2

variable {T P w}

/-- **Witness families, property (W) and their count.** For `B` contained in a `k`-tile there
is a family `M` of at most `witnessCount k` subsets of `B`, each with exactly `2^k` points, such
that every subset of `B` that is not `k`-sparse contains a member of `M`. -/
theorem exists_witness (hT : 0 < T) (hP : 0 < P) (hw : 0 < w) :
    ∀ (k : ℕ) (B : Set (ℤ × ℤ)), (∃ i j : ℤ, B ⊆ Tile T P w k i j) →
      ∃ M : Finset (Finset (ℤ × ℤ)), M.card ≤ witnessCount T P w k ∧
        (∀ H ∈ M, H.card = 2 ^ k ∧ (↑H : Set (ℤ × ℤ)) ⊆ B) ∧
        ∀ G : Set (ℤ × ℤ), G ⊆ B → ¬Sparse T P w k G →
          ∃ H ∈ M, (↑H : Set (ℤ × ℤ)) ⊆ G := by
  classical
  intro k
  induction k with
  | zero =>
    rintro B ⟨i, j, hB⟩
    -- the 0-tile as a finite set of `2w · 2w` points
    let F : Finset (ℤ × ℤ) :=
      Finset.Ico (i * w) ((i + 2) * w) ×ˢ Finset.Ico (j * w) ((j + 2) * w)
    have hF : ∀ x : ℤ × ℤ, x ∈ B → x ∈ F := by
      intro x hx
      have := mem_Tile.1 (hB hx)
      simp only [tUnit, sUnit, pow_zero, mul_one] at this
      simp only [F, Finset.mem_product, Finset.mem_Ico]
      exact ⟨⟨this.1, this.2.1⟩, this.2.2.1, this.2.2.2⟩
    have hFcard : F.card = 4 * w ^ 2 := by
      have e1 : ((i + 2) * w - i * w : ℤ) = ((2 * w : ℕ) : ℤ) := by push_cast; ring
      have e2 : ((j + 2) * w - j * w : ℤ) = ((2 * w : ℕ) : ℤ) := by push_cast; ring
      simp only [F, Finset.card_product, Int.card_Ico, e1, e2, Int.toNat_natCast]
      ring
    refine ⟨(F.filter (· ∈ B)).image (fun x => ({x} : Finset (ℤ × ℤ))), ?_, ?_, ?_⟩
    · calc ((F.filter (· ∈ B)).image (fun x => ({x} : Finset (ℤ × ℤ)))).card
          ≤ (F.filter (· ∈ B)).card := Finset.card_image_le
        _ ≤ F.card := Finset.card_filter_le _ _
        _ = witnessCount T P w 0 := hFcard
    · intro H hH
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hH
      refine ⟨by simp, ?_⟩
      simpa using (Finset.mem_filter.1 hx).2
    · intro G hG hns
      have hne : G.Nonempty := Set.nonempty_iff_ne_empty.2 hns
      obtain ⟨x, hx⟩ := hne
      refine ⟨{x}, Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hF x (hG hx), hG hx⟩, rfl⟩, ?_⟩
      simpa using hx
  | succ k ih =>
    rintro B ⟨i, j, hB⟩
    choose M hMcard hMprop hMcov using fun p : ℤ × ℤ =>
      ih (B ∩ Tile T P w k p.1 p.2) ⟨p.1, p.2, Set.inter_subset_right⟩
    -- indices of the `k`-tiles that can meet the `(k+1)`-tile containing `B`
    let 𝒯 : Finset (ℤ × ℤ) :=
      Finset.Icc (i * T - 1) (i * T + 2 * T - 1) ×ˢ Finset.Icc (j * P - 1) (j * P + 2 * P - 1)
    have h𝒯card : 𝒯.card = tileCount T P := by
      have e1 : (i * T + 2 * T - 1 + 1 - (i * T - 1) : ℤ) = ((2 * T + 1 : ℕ) : ℤ) := by
        push_cast; ring
      have e2 : (j * P + 2 * P - 1 + 1 - (j * P - 1) : ℤ) = ((2 * P + 1 : ℕ) : ℤ) := by
        push_cast; ring
      simp only [𝒯, Finset.card_product, Int.card_Icc, e1, e2, Int.toNat_natCast, tileCount]
    -- ordered pairs of disjoint tiles
    let pairs : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := (𝒯 ×ˢ 𝒯).filter (fun pq =>
      toLex pq.1 < toLex pq.2 ∧
        Disjoint (Tile T P w k pq.1.1 pq.1.2) (Tile T P w k pq.2.1 pq.2.2))
    have hpairs : pairs.card ≤ (tileCount T P).choose 2 := by
      rw [← h𝒯card, ← Sym2.card_image_offDiag]
      refine Finset.card_le_card_of_injOn (fun pq => s(pq.1, pq.2)) ?_ ?_
      · intro pq hpq
        obtain ⟨hmem, hlt, -⟩ := Finset.mem_filter.1 hpq
        obtain ⟨h1, h2⟩ := Finset.mem_product.1 hmem
        refine Finset.mem_image.2 ⟨pq, Finset.mem_offDiag.2 ⟨h1, h2, ?_⟩, rfl⟩
        intro e
        rw [e] at hlt
        exact lt_irrefl _ hlt
      · intro pq hpq pq' hpq' e
        have hlt := (Finset.mem_filter.1 hpq).2.1
        have hlt' := (Finset.mem_filter.1 hpq').2.1
        rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact Prod.ext e1 e2
        · rw [e1, e2] at hlt
          exact absurd hlt (lt_asymm hlt')
    let Mnew : Finset (Finset (ℤ × ℤ)) :=
      pairs.biUnion (fun pq => (M pq.1 ×ˢ M pq.2).image (fun HH => HH.1 ∪ HH.2))
    refine ⟨Mnew, ?_, ?_, ?_⟩
    · calc Mnew.card ≤ pairs.card * witnessCount T P w k ^ 2 := by
            refine Finset.card_biUnion_le_card_mul _ _ _ (fun pq _ => ?_)
            refine Finset.card_image_le.trans ?_
            rw [Finset.card_product, sq]
            exact Nat.mul_le_mul (hMcard _) (hMcard _)
        _ ≤ (tileCount T P).choose 2 * witnessCount T P w k ^ 2 :=
            Nat.mul_le_mul_right _ hpairs
    · intro H hH
      obtain ⟨pq, hpq, hH⟩ := Finset.mem_biUnion.1 hH
      obtain ⟨HH, hHH, rfl⟩ := Finset.mem_image.1 hH
      obtain ⟨h0, h1⟩ := Finset.mem_product.1 hHH
      have hdisj := (Finset.mem_filter.1 hpq).2.2
      obtain ⟨c0, s0⟩ := hMprop pq.1 HH.1 h0
      obtain ⟨c1, s1⟩ := hMprop pq.2 HH.2 h1
      have hd : Disjoint HH.1 HH.2 := by
        rw [Finset.disjoint_left]
        intro x hx0 hx1
        exact Set.disjoint_left.1 hdisj (s0 (Finset.mem_coe.2 hx0)).2
          (s1 (Finset.mem_coe.2 hx1)).2
      refine ⟨?_, ?_⟩
      · rw [Finset.card_union_of_disjoint hd, c0, c1, pow_succ]
        ring
      · rw [Finset.coe_union]
        exact Set.union_subset (fun x hx => (s0 hx).1) (fun x hx => (s1 hx).1)
    · intro G hG hns
      -- a bad `k`-tile meets the `(k+1)`-tile containing `B`, so its index is in `𝒯`
      have hidx : ∀ p : ℤ × ℤ, ¬Sparse T P w k (G ∩ Tile T P w k p.1 p.2) → p ∈ 𝒯 := by
        intro p hp
        have hne : (G ∩ Tile T P w k p.1 p.2).Nonempty := by
          rw [Set.nonempty_iff_ne_empty]
          intro e
          rw [e] at hp
          exact hp (sparse_empty k)
        obtain ⟨x, hxG, hxt⟩ := hne
        have := tile_index_mem hT hP hw hxt (hB (hG hxG))
        simp only [𝒯, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨this.1, this.2.1⟩, this.2.2.1, this.2.2.2⟩
      have main : ∀ p q : ℤ × ℤ, toLex p < toLex q →
          Disjoint (Tile T P w k p.1 p.2) (Tile T P w k q.1 q.2) →
          ¬Sparse T P w k (G ∩ Tile T P w k p.1 p.2) →
          ¬Sparse T P w k (G ∩ Tile T P w k q.1 q.2) →
          ∃ H ∈ Mnew, (↑H : Set (ℤ × ℤ)) ⊆ G := by
        intro p q hlt hdisj hp hq
        obtain ⟨H0, hH0, hs0⟩ := hMcov p (G ∩ Tile T P w k p.1 p.2)
          (Set.inter_subset_inter_left _ hG) hp
        obtain ⟨H1, hH1, hs1⟩ := hMcov q (G ∩ Tile T P w k q.1 q.2)
          (Set.inter_subset_inter_left _ hG) hq
        refine ⟨H0 ∪ H1, Finset.mem_biUnion.2 ⟨(p, q), Finset.mem_filter.2
          ⟨Finset.mem_product.2 ⟨hidx p hp, hidx q hq⟩, hlt, hdisj⟩,
          Finset.mem_image.2 ⟨(H0, H1), Finset.mem_product.2 ⟨hH0, hH1⟩, rfl⟩⟩, ?_⟩
        rw [Finset.coe_union]
        exact Set.union_subset (fun x hx => (hs0 hx).1) (fun x hx => (hs1 hx).1)
      obtain ⟨p, q, hdisj, hp, hq⟩ := exists_disjoint_bad_tiles hT hP hw k G hns
      rcases lt_trichotomy (toLex p) (toLex q) with hlt | heq | hgt
      · exact main p q hlt hdisj hp hq
      · have hpq : p = q := toLex.injective heq
        subst hpq
        have he : Tile T P w k p.1 p.2 = ∅ := disjoint_self.1 hdisj
        rw [he, Set.inter_empty] at hp
        exact absurd (sparse_empty k) hp
      · exact main q p hgt hdisj.symm hq hp

/-! ### The numerical recursion -/

variable (T P w)

/-- The bound of the manuscript: `s₀ = 4w²ρ`, `s_{k+1} = (m²/2) · s_k²`. -/
noncomputable def sparseBound (ρ : ℝ) : ℕ → ℝ
  | 0 => 4 * (w : ℝ) ^ 2 * ρ
  | k + 1 => (tileCount T P : ℝ) ^ 2 / 2 * sparseBound ρ k ^ 2

theorem tileCount_pos : 0 < tileCount T P := by
  unfold tileCount
  positivity

/-- Closed form of the manuscript's recursion: `s_k = (2/m²) · (2w²m²ρ) ^ 2^k`. -/
theorem sparseBound_eq (ρ : ℝ) (k : ℕ) :
    sparseBound T P w ρ k =
      2 / (tileCount T P : ℝ) ^ 2 * (2 * (w : ℝ) ^ 2 * (tileCount T P : ℝ) ^ 2 * ρ) ^ 2 ^ k := by
  have hm : (tileCount T P : ℝ) ≠ 0 := by exact_mod_cast (tileCount_pos T P).ne'
  induction k with
  | zero =>
    simp only [sparseBound, pow_zero, pow_one]
    field_simp
    ring
  | succ k ih =>
    simp only [sparseBound, ih]
    rw [pow_succ 2 k, pow_mul]
    field_simp

/-- `witnessCount k · ρ ^ 2^k ≤ s_k`. -/
theorem witnessCount_mul_le (ρ : ℝ) (hρ : 0 ≤ ρ) (k : ℕ) :
    (witnessCount T P w k : ℝ) * ρ ^ 2 ^ k ≤ sparseBound T P w ρ k := by
  induction k with
  | zero =>
    simp only [witnessCount, sparseBound, pow_zero, pow_one]
    push_cast
    exact le_refl _
  | succ k ih =>
    have h0 : 0 ≤ (witnessCount T P w k : ℝ) * ρ ^ 2 ^ k := by positivity
    have hc : ((tileCount T P).choose 2 : ℝ) ≤ (tileCount T P : ℝ) ^ 2 / 2 := by
      rw [Nat.cast_choose_two]
      have : (0 : ℝ) ≤ (tileCount T P : ℝ) := by positivity
      nlinarith
    have hc0 : (0 : ℝ) ≤ ((tileCount T P).choose 2 : ℝ) := by positivity
    calc (witnessCount T P w (k + 1) : ℝ) * ρ ^ 2 ^ (k + 1)
        = ((tileCount T P).choose 2 : ℝ) * ((witnessCount T P w k : ℝ) * ρ ^ 2 ^ k) ^ 2 := by
          simp only [witnessCount]
          push_cast
          rw [pow_succ 2 k, pow_mul]
          ring
      _ ≤ (tileCount T P : ℝ) ^ 2 / 2 * sparseBound T P w ρ k ^ 2 := by
          gcongr
      _ = sparseBound T P w ρ (k + 1) := rfl

end Counting

/-! ## The probability bound -/

section Probability

variable {T P w : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- **Sparsity under the product bound, counting form.** Let `E` be a random subset of `ℤ × ℤ`
such that `μ{H ⊆ E} ≤ ρ ^ |H|` for every finite `H`. If `B` is contained in a `k`-tile, then
`μ{E ∩ B is not k-sparse} ≤ witnessCount k · ρ ^ 2^k`. -/
theorem measure_not_sparse_le (hT : 0 < T) (hP : 0 < P) (hw : 0 < w) (μ : Measure Ω)
    (E : Ω → Set (ℤ × ℤ)) (ρ : ℝ≥0∞)
    (hE : ∀ H : Finset (ℤ × ℤ), μ {ω | (↑H : Set (ℤ × ℤ)) ⊆ E ω} ≤ ρ ^ H.card)
    (k : ℕ) (B : Set (ℤ × ℤ)) (hB : ∃ i j : ℤ, B ⊆ Tile T P w k i j) :
    μ {ω | ¬Sparse T P w k (E ω ∩ B)} ≤ (witnessCount T P w k : ℝ≥0∞) * ρ ^ 2 ^ k := by
  obtain ⟨M, hMcard, hMprop, hMcov⟩ := exists_witness hT hP hw k B hB
  have hsub : {ω | ¬Sparse T P w k (E ω ∩ B)} ⊆
      ⋃ H ∈ M, {ω | (↑H : Set (ℤ × ℤ)) ⊆ E ω} := by
    intro ω hω
    obtain ⟨H, hH, hHE⟩ := hMcov (E ω ∩ B) Set.inter_subset_right hω
    exact Set.mem_biUnion hH (fun x hx => (hHE hx).1)
  calc μ {ω | ¬Sparse T P w k (E ω ∩ B)}
      ≤ μ (⋃ H ∈ M, {ω | (↑H : Set (ℤ × ℤ)) ⊆ E ω}) := measure_mono hsub
    _ ≤ ∑ H ∈ M, μ {ω | (↑H : Set (ℤ × ℤ)) ⊆ E ω} := measure_biUnion_finset_le M _
    _ ≤ ∑ _H ∈ M, ρ ^ 2 ^ k := Finset.sum_le_sum (fun H hH => by
        have := hE H
        rwa [(hMprop H hH).1] at this)
    _ = (M.card : ℝ≥0∞) * ρ ^ 2 ^ k := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (witnessCount T P w k : ℝ≥0∞) * ρ ^ 2 ^ k := by
        gcongr

/-- **Sparsity under the product bound, closed form** (the manuscript's theorem "Sparsity under the product bound" for a
set inside one tile). With `m = (2T+1)(2P+1)` and `0 ≤ ρ`:
`μ{E ∩ B is not k-sparse} ≤ (2/m²) · (2w²m²ρ) ^ 2^k`. -/
theorem measure_not_sparse_le_closed (hT : 0 < T) (hP : 0 < P) (hw : 0 < w) (μ : Measure Ω)
    (E : Ω → Set (ℤ × ℤ)) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hE : ∀ H : Finset (ℤ × ℤ),
      μ {ω | (↑H : Set (ℤ × ℤ)) ⊆ E ω} ≤ ENNReal.ofReal ρ ^ H.card)
    (k : ℕ) (B : Set (ℤ × ℤ)) (hB : ∃ i j : ℤ, B ⊆ Tile T P w k i j) :
    μ {ω | ¬Sparse T P w k (E ω ∩ B)} ≤
      ENNReal.ofReal (2 / (tileCount T P : ℝ) ^ 2 *
        (2 * (w : ℝ) ^ 2 * (tileCount T P : ℝ) ^ 2 * ρ) ^ 2 ^ k) := by
  refine (measure_not_sparse_le hT hP hw μ E _ hE k B hB).trans ?_
  rw [← sparseBound_eq, ← ENNReal.ofReal_pow hρ, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (witnessCount_mul_le T P w ρ hρ k)

/-- **(S2)(c)**, as index bounds: a `k`-tile of index `(i, j)` that meets the `k`-window
`[a, a+u) × [b, b+v)` has `⌊a/u⌋ - 1 ≤ i ≤ ⌊a/u⌋ + 1` and `⌊b/v⌋ - 1 ≤ j ≤ ⌊b/v⌋ + 1`; there are
9 such indices. -/
theorem tile_index_of_window (hT : 0 < T) (hP : 0 < P) (hw : 0 < w) {k : ℕ} {a b i j : ℤ}
    {x : ℤ × ℤ} (hx : x ∈ Tile T P w k i j)
    (h1 : a ≤ x.1) (h2 : x.1 < a + tUnit T w k) (h3 : b ≤ x.2) (h4 : x.2 < b + sUnit P w k) :
    a / tUnit T w k - 1 ≤ i ∧ i ≤ a / tUnit T w k + 1 ∧
      b / sUnit P w k - 1 ≤ j ∧ j ≤ b / sUnit P w k + 1 := by
  rw [mem_Tile] at hx
  obtain ⟨c1, c2, c3, c4⟩ := hx
  have hu := tUnit_pos hT hw k
  have hv := sUnit_pos hP hw k
  have a1 := Int.ediv_mul_le a hu.ne'
  have a2 := Int.lt_ediv_add_one_mul_self a hu
  have b1 := Int.ediv_mul_le b hv.ne'
  have b2 := Int.lt_ediv_add_one_mul_self b hv
  have e1 : i * tUnit T w k < (a / tUnit T w k + 2) * tUnit T w k := by linarith
  have e2 : a / tUnit T w k * tUnit T w k < (i + 2) * tUnit T w k := by linarith
  have e3 : j * sUnit P w k < (b / sUnit P w k + 2) * sUnit P w k := by linarith
  have e4 : b / sUnit P w k * sUnit P w k < (j + 2) * sUnit P w k := by linarith
  have f1 := lt_of_mul_lt_mul_right e1 hu.le
  have f2 := lt_of_mul_lt_mul_right e2 hu.le
  have f3 := lt_of_mul_lt_mul_right e3 hv.le
  have f4 := lt_of_mul_lt_mul_right e4 hv.le
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- From one tile to a union of `N` windows: if `c` bounds the probability of non-sparsity on
every set contained in a `k`-tile, then `9·N·c` bounds it on every set covered by `N`
`k`-windows (each window meets at most 9 tiles, and sparsity is decided on tiles). -/
theorem measure_not_sparse_union_le (hT : 0 < T) (hP : 0 < P) (hw : 0 < w) (μ : Measure Ω)
    (E : Ω → Set (ℤ × ℤ)) (k : ℕ) (c : ℝ≥0∞)
    (hc : ∀ B : Set (ℤ × ℤ), (∃ i j : ℤ, B ⊆ Tile T P w k i j) →
      μ {ω | ¬Sparse T P w k (E ω ∩ B)} ≤ c)
    (N : ℕ) (I : Fin N → Set (ℤ × ℤ)) (hI : ∀ n, IsWindow T P w k (I n))
    (B : Set (ℤ × ℤ)) (hB : B ⊆ ⋃ n, I n) :
    μ {ω | ¬Sparse T P w k (E ω ∩ B)} ≤ 9 * N * c := by
  classical
  choose a b hab using fun n => isWindow_iff.1 (hI n)
  let idx : Fin N → Finset (ℤ × ℤ) := fun n =>
    Finset.Icc (a n / tUnit T w k - 1) (a n / tUnit T w k + 1) ×ˢ
      Finset.Icc (b n / sUnit P w k - 1) (b n / sUnit P w k + 1)
  have hidxcard : ∀ n, (idx n).card = 9 := by
    intro n
    have e : ∀ q : ℤ, q + 1 + 1 - (q - 1) = ((3 : ℕ) : ℤ) := fun q => by push_cast; ring
    simp only [idx, Finset.card_product, Int.card_Icc, e, Int.toNat_natCast]
  have hsub : {ω | ¬Sparse T P w k (E ω ∩ B)} ⊆
      ⋃ n, ⋃ p ∈ idx n, {ω | ¬Sparse T P w k (E ω ∩ (B ∩ Tile T P w k p.1 p.2))} := by
    intro ω hω
    by_contra hcon
    apply hω
    apply sparse_of_tiles hT hP hw
    intro i j
    by_contra hns
    have hne : (E ω ∩ B ∩ Tile T P w k i j).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro e
      rw [e] at hns
      exact hns (sparse_empty k)
    obtain ⟨x, ⟨_, hxB⟩, hxt⟩ := hne
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hB hxB)
    apply hcon
    refine Set.mem_iUnion.2 ⟨n, Set.mem_biUnion (x := (i, j)) ?_ ?_⟩
    · rw [hab n] at hn
      obtain ⟨h1, h2, h3, h4⟩ := hn
      have := tile_index_of_window hT hP hw hxt h1 h2 h3 h4
      show (i, j) ∈ idx n
      exact Finset.mem_product.2
        ⟨Finset.mem_Icc.2 ⟨this.1, this.2.1⟩, Finset.mem_Icc.2 ⟨this.2.2.1, this.2.2.2⟩⟩
    · show ¬Sparse T P w k (E ω ∩ (B ∩ Tile T P w k i j))
      rwa [← Set.inter_assoc]
  calc μ {ω | ¬Sparse T P w k (E ω ∩ B)}
      ≤ μ (⋃ n, ⋃ p ∈ idx n, {ω | ¬Sparse T P w k (E ω ∩ (B ∩ Tile T P w k p.1 p.2))}) :=
        measure_mono hsub
    _ ≤ ∑ n, μ (⋃ p ∈ idx n, {ω | ¬Sparse T P w k (E ω ∩ (B ∩ Tile T P w k p.1 p.2))}) :=
        measure_iUnion_fintype_le μ _
    _ ≤ ∑ n, ∑ p ∈ idx n, μ {ω | ¬Sparse T P w k (E ω ∩ (B ∩ Tile T P w k p.1 p.2))} :=
        Finset.sum_le_sum (fun n _ => measure_biUnion_finset_le _ _)
    _ ≤ ∑ n : Fin N, ∑ _p ∈ idx n, c :=
        Finset.sum_le_sum (fun n _ => Finset.sum_le_sum (fun p _ =>
          hc _ ⟨p.1, p.2, Set.inter_subset_right⟩))
    _ = 9 * N * c := by
        simp only [Finset.sum_const, hidxcard, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
        push_cast
        ring

/-- **The manuscript's theorem "Sparsity under the product bound"** (union of `N` windows).
Let `E` be a random subset of `ℤ × ℤ` with `μ{H ⊆ E} ≤ ρ ^ |H|` for every finite `H`, `ρ ≥ 0`,
and let `B` be covered by `N` `k`-windows. Then, with `m = (2T+1)(2P+1)`,
`μ{E ∩ B is not k-sparse} ≤ 9·N·(2/m²)·(2w²m²ρ) ^ 2^k`. -/
theorem measure_not_sparse_le_windows (hT : 0 < T) (hP : 0 < P) (hw : 0 < w) (μ : Measure Ω)
    (E : Ω → Set (ℤ × ℤ)) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hE : ∀ H : Finset (ℤ × ℤ),
      μ {ω | (↑H : Set (ℤ × ℤ)) ⊆ E ω} ≤ ENNReal.ofReal ρ ^ H.card)
    (k N : ℕ) (I : Fin N → Set (ℤ × ℤ)) (hI : ∀ n, IsWindow T P w k (I n))
    (B : Set (ℤ × ℤ)) (hB : B ⊆ ⋃ n, I n) :
    μ {ω | ¬Sparse T P w k (E ω ∩ B)} ≤
      9 * N * ENNReal.ofReal (2 / (tileCount T P : ℝ) ^ 2 *
        (2 * (w : ℝ) ^ 2 * (tileCount T P : ℝ) ^ 2 * ρ) ^ 2 ^ k) :=
  measure_not_sparse_union_le hT hP hw μ E k _
    (fun B' hB' => measure_not_sparse_le_closed hT hP hw μ E ρ hρ hE k B' hB') N I hI B hB

/-- The strict numerical bound of Gács 1986, Lemma 4.1, at every positive level.
The parameter `k` below is one less than the level. -/
theorem measure_not_sparse_lt_exponent (hT : 0 < T) (hP : 0 < P) (hw : 0 < w)
    (μ : Measure Ω) (E : Ω → Set (ℤ × ℤ)) (ρ : ℝ) (hρ : 0 < ρ)
    (hsmall : (2 * (w : ℝ)^2 * (tileCount T P : ℝ)^2)^4 * ρ ≤ 1)
    (hE : ∀ H : Finset (ℤ × ℤ),
      μ {ω | (↑H : Set (ℤ × ℤ)) ⊆ E ω} ≤ ENNReal.ofReal ρ ^ H.card)
    (k N : ℕ) (hN : 0 < N) (I : Fin N → Set (ℤ × ℤ))
    (hI : ∀ n, IsWindow T P w (k+1) (I n))
    (B : Set (ℤ × ℤ)) (hB : B ⊆ ⋃ n, I n) :
    μ {ω | ¬Sparse T P w (k+1) (E ω ∩ B)} <
      ENNReal.ofReal ((N : ℝ) * ρ ^ (((2^k : ℕ) : ℝ) + 1/2)) := by
  let m := (tileCount T P : ℝ)
  let A := 2 * (w : ℝ)^2 * m^2
  have hm : 9 ≤ m := by
    have hn : 3 * 3 ≤ tileCount T P := Nat.mul_le_mul (by omega) (by omega)
    change 9 ≤ tileCount T P at hn
    unfold m
    exact_mod_cast hn
  have hA : 1 ≤ A := by
    have hw1 : 1 ≤ (w : ℝ) := by exact_mod_cast hw
    have hm1 : 1 ≤ m := by linarith
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hw1)) (one_le_pow₀ hm1)
  have ha : A^4 * ρ ≤ 1 := hsmall
  have h1 : ρ ≤ 1 :=
    (le_mul_of_one_le_left hρ.le (one_le_pow₀ hA)).trans ha
  have hs : A^2 * ρ ≤ Real.sqrt ρ := by
    apply Real.le_sqrt_of_sq_le
    calc (A^2 * ρ)^2 = A^4 * ρ * ρ := by ring
      _ ≤ ρ := mul_le_of_le_one_left hρ.le ha
  have hpow : (A * ρ) ^ 2 ^ (k+1) ≤ ρ ^ (((2^k : ℕ) : ℝ) + 1/2) := by
    rw [pow_succ', pow_mul, Real.rpow_add hρ, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    calc
      _ = ρ ^ (2 ^ k) * (A^2 * ρ) ^ (2 ^ k) := by rw [← mul_pow]; congr 1; ring
      _ ≤ ρ ^ (2 ^ k) * Real.sqrt ρ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (pow_le_of_le_one (by positivity) (hs.trans (Real.sqrt_le_one.mpr h1))
          (by positivity)).trans hs
  have hp : 9 * (N : ℝ) * (2 / m^2) < N := by
    rw [← mul_div_assoc, div_lt_iff₀ (by nlinarith : (0 : ℝ) < m^2)]
    calc 9 * (N : ℝ) * 2 = (N : ℝ) * 18 := by ring
      _ < _ := mul_lt_mul_of_pos_left (by nlinarith) (by positivity)
  apply lt_of_le_of_lt (measure_not_sparse_le_windows hT hP hw μ E ρ hρ.le hE (k+1) N I hI B hB)
  have hr : 9 * (N : ℝ) * (2 / m^2 * (A * ρ) ^ 2 ^ (k+1)) <
      (N : ℝ) * ρ ^ (((2^k : ℕ) : ℝ) + 1/2) := by
    rw [← mul_assoc]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hp (by positivity))
      (mul_le_mul_of_nonneg_left hpow (by positivity))
  have he := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hr
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_natCast] at he
  norm_num only [ENNReal.ofReal_ofNat] at he
  exact he

end Probability

/-! ## Application to the violation set of a history -/

section History

variable {S : Type*} [MeasurableSpace S] {T P w : ℕ}

/-- The set of violated updates of a history on `ℤ`, as a set of space-time points
`(time, site) : ℤ × ℤ` (update `(t, x)` ↦ point `(t, x)`; no points at negative times). -/
def errorSet (F : ℕ → Step ℤ S) (η : History ℤ S) : Set (ℤ × ℤ) :=
  {x | 0 ≤ x.1 ∧ (x.1.toNat, x.2) ∈ violSetT F η}

/-- `ProductBounded` is exactly the hypothesis of the sparsity lemma for `errorSet`. -/
theorem ProductBounded.subset_errorSet_le {F : ℕ → Step ℤ S} {ρ : ℝ≥0∞}
    {μ : Measure (History ℤ S)} (h : ProductBounded F ρ μ) (H : Finset (ℤ × ℤ)) :
    μ {η | (↑H : Set (ℤ × ℤ)) ⊆ errorSet F η} ≤ ρ ^ H.card := by
  classical
  by_cases hneg : ∀ x ∈ H, 0 ≤ x.1
  · have hcard : (H.image (fun x : ℤ × ℤ => (x.1.toNat, x.2))).card = H.card := by
      refine Finset.card_image_of_injOn (fun x hx y hy e => ?_)
      have h1 := hneg x hx
      have h2 := hneg y hy
      simp only [Prod.mk.injEq] at e
      refine Prod.ext ?_ e.2
      have := e.1
      omega
    rw [← hcard]
    refine (measure_mono ?_).trans (h _)
    intro η hη p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
    exact (hη (Finset.mem_coe.2 hx)).2
  · push Not at hneg
    obtain ⟨x, hx, hx0⟩ := hneg
    have : {η : History ℤ S | (↑H : Set (ℤ × ℤ)) ⊆ errorSet F η} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro η hη
      exact absurd (hη (Finset.mem_coe.2 hx)).1 (not_le.2 hx0)
    rw [this, measure_empty]
    exact zero_le

/-- **Sparsity of the errors of a product-bounded history.** If the violation set of `μ`
satisfies Toom's/Gács's product bound with parameter `ρ ≥ 0`, then for every set `B` of
space-time points contained in a `k`-tile, the violated updates in `B` fail to be `k`-sparse
with probability at most `(2/m²) · (2w²m²ρ) ^ 2^k`, `m = (2T+1)(2P+1)`. -/
theorem ProductBounded.measure_not_sparse_le (hT : 0 < T) (hP : 0 < P) (hw : 0 < w)
    {F : ℕ → Step ℤ S} {ρ : ℝ} (hρ : 0 ≤ ρ) {μ : Measure (History ℤ S)}
    (h : ProductBounded F (ENNReal.ofReal ρ) μ) (k : ℕ) (B : Set (ℤ × ℤ))
    (hB : ∃ i j : ℤ, B ⊆ Tile T P w k i j) :
    μ {η | ¬Sparse T P w k (errorSet F η ∩ B)} ≤
      ENNReal.ofReal (2 / (tileCount T P : ℝ) ^ 2 *
        (2 * (w : ℝ) ^ 2 * (tileCount T P : ℝ) ^ 2 * ρ) ^ 2 ^ k) :=
  measure_not_sparse_le_closed hT hP hw μ (errorSet F) ρ hρ h.subset_errorSet_le k B hB

end History

end Gacs
