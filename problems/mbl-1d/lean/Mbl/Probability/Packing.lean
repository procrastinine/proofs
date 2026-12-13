module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# How many separated parameter values can support large matrix elements?

At each exceptional parameter a matrix gives a vector in a common subspace.
A separated family makes the coordinate indexed by the parameter large compared
to the other coordinates. Summing the squared coordinate bounds in an orthonormal
basis of the subspace bounds the packing number by twice its dimension.
-/

@[expose] public section

noncomputable section

open Finset Module

namespace Mbl.Probability

variable {J 𝕜 : Type*} [Fintype J] [RCLike 𝕜]

private lemma coord_sq_le (U : Submodule 𝕜 (EuclideanSpace 𝕜 J))
    (x : U) (j : J) :
    ‖(x : EuclideanSpace 𝕜 J) j‖ ^ 2 ≤ ‖x‖ ^ 2 *
      ∑ a, ‖((stdOrthonormalBasis 𝕜 U a : U) : EuclideanSpace 𝕜 J) j‖ ^ 2 := by
  let b := stdOrthonormalBasis 𝕜 U
  let ev : U →ₗ[𝕜] 𝕜 := (EuclideanSpace.projₗ j).comp U.subtype
  have hx : (x : EuclideanSpace 𝕜 J) j =
      ∑ a, b.repr x a * (b a : EuclideanSpace 𝕜 J) j := by
    have h := congrArg ev (b.sum_repr x)
    rw [map_sum] at h
    simp only [map_smul, smul_eq_mul] at h
    exact h.symm
  rw [hx]
  calc
    _ ≤ (∑ a, ‖b.repr x a‖ * ‖(b a : EuclideanSpace 𝕜 J) j‖) ^ 2 := by
      gcongr
      simpa only [norm_mul] using
        norm_sum_le univ (fun a => b.repr x a * (b a : EuclideanSpace 𝕜 J) j)
    _ ≤ (∑ a, ‖b.repr x a‖ ^ 2) * ∑ a, ‖(b a : EuclideanSpace 𝕜 J) j‖ ^ 2 :=
      sum_mul_sq_le_sq_mul_sq univ _ _
    _ = _ := by rw [← EuclideanSpace.norm_sq_eq, b.repr.norm_map]

/-- If every coordinate is seen in some nonzero vector in the range of a
linear map, with at least half its squared norm in that coordinate, then the
number of coordinates is at most twice the dimension of the source. -/
theorem card_le_twice_of_coordinate {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    [FiniteDimensional 𝕜 E] (f : E →ₗ[𝕜] EuclideanSpace 𝕜 J) (v : J → E)
    (hne : ∀ j, 0 < ‖f (v j) j‖)
    (h : ∀ j, ‖f (v j)‖ ^ 2 ≤ 2 * ‖f (v j) j‖ ^ 2) :
    Fintype.card J ≤ 2 * finrank 𝕜 E := by
  let U := LinearMap.range f
  let b := stdOrthonormalBasis 𝕜 U
  have hj (j : J) : 1 ≤ 2 * ∑ a, ‖(b a : EuclideanSpace 𝕜 J) j‖ ^ 2 := by
    let x : U := ⟨f (v j), v j, rfl⟩
    have hpos : 0 < ‖f (v j)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact lt_of_lt_of_le (sq_pos_of_pos (hne j))
        (single_le_sum (fun i _ => sq_nonneg ‖f (v j) i‖) (mem_univ j))
    apply le_of_mul_le_mul_left _ hpos
    rw [mul_one, ← mul_assoc, mul_comm _ 2, mul_assoc]
    exact (h j).trans (mul_le_mul_of_nonneg_left (coord_sq_le U x j) (by norm_num))
  have hsum := sum_le_sum (s := univ) (fun j _ => hj j)
  rw [← mul_sum, sum_comm] at hsum
  have hb (a) : (∑ j, ‖(b a : EuclideanSpace 𝕜 J) j‖ ^ 2) = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, Submodule.norm_coe, b.norm_eq_one, one_pow]
  simp only [hb, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  have hcard : Fintype.card J ≤ 2 * finrank 𝕜 U := by exact_mod_cast hsum
  exact hcard.trans (Nat.mul_le_mul_left 2 f.finrank_range_le)


private theorem inverse_square_sum (t : Finset ℕ) (ht : ∀ k ∈ t, 1 ≤ k) :
    (∑ k ∈ t, (1 / (k : ℝ)) ^ 2) ≤ 2 := by
  let f : ℕ → ℝ := fun k => -(1 / (k : ℝ))
  let n := t.sup id + 1
  have hn : 1 ≤ n := Nat.le_add_left _ _
  have ht' : t ⊆ Ico 1 n := by
    intro k hk
    exact mem_Ico.mpr ⟨ht k hk, Nat.lt_succ_of_le (le_sup (f := id) hk)⟩
  calc
    _ ≤ ∑ k ∈ Ico 1 n, (1 / (k : ℝ)) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg ht' (fun _ _ _ => sq_nonneg _)
    _ ≤ ∑ k ∈ Ico 1 n, 2 * (f (k + 1) - f k) := by
      refine sum_le_sum fun k hk => ?_
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (mem_Ico.mp hk).1
      have hk0 : (0 : ℝ) < k := by linarith
      simp only [f, Nat.cast_add, Nat.cast_one]
      field_simp
      linarith
    _ ≤ 2 := by
      rw [← mul_sum, sum_Ico_sub f hn]
      simp only [f, Nat.cast_one, div_one]
      linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]

omit [Fintype J] in
/-- A separated sequence on one side of the origin is summable against the
inverse-square kernel with a uniform constant. -/
private theorem half_line_sum (t : Finset J) (d a : J → ℝ) {c : ℝ}
    (hd : ∀ i ∈ t, 1 ≤ d i)
    (ha : ∀ i ∈ t, 0 ≤ a i)
    (hsep : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → 1 ≤ |d i - d j|)
    (hbound : ∀ i ∈ t, a i * d i ≤ c) :
    (∑ i ∈ t, (a i) ^ 2) ≤ c ^ 2 * 2 := by
  let k := fun i => ⌊d i⌋₊
  have hk (i) (hi : i ∈ t) : 1 ≤ k i := Nat.le_floor (by simpa using hd i hi)
  have hle (i) (hi : i ∈ t) : (k i : ℝ) ≤ d i :=
    Nat.floor_le ((zero_le_one' ℝ).trans (hd i hi))
  have hinj : Set.InjOn k ↑t := by
    intro i hi j hj hij
    have hi' : d i < (k i : ℝ) + 1 := Nat.lt_floor_add_one _
    have hj' : d j < (k j : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [hij] at hi'
    have hi'' := hle i hi
    rw [hij] at hi''
    by_contra hne
    exact (not_lt.mpr (hsep i hi j hj hne)) (abs_lt.mpr
      ⟨by linarith, by linarith [hle j hj]⟩)
  calc
    _ ≤ ∑ i ∈ t, c ^ 2 * (1 / (k i : ℝ)) ^ 2 := by
      refine sum_le_sum fun i hi => ?_
      have hki : (0 : ℝ) < k i := by exact_mod_cast hk i hi
      have hbi : a i * (k i : ℝ) ≤ c :=
        (mul_le_mul_of_nonneg_left (hle i hi) (ha i hi)).trans (hbound i hi)
      rw [← mul_pow, ← mul_div_assoc, mul_one]
      exact pow_le_pow_left₀ (ha i hi) ((le_div_iff₀ hki).mpr hbi) 2
    _ ≤ c ^ 2 * 2 := by
      rw [← mul_sum, ← sum_image (f := fun n : ℕ => (1 / (n : ℝ)) ^ 2) hinj]
      refine mul_le_mul_of_nonneg_left (inverse_square_sum _ ?_) (sq_nonneg _)
      intro n hn
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
      exact hk i hi


theorem off_diagonal_sum (s : J → ℝ) (v : EuclideanSpace 𝕜 J)
    {h η : ℝ} (hh : 0 < h) (j : J) [DecidableEq J]
    (hsep : ∀ i k, i ≠ k → h ≤ |s i - s k|)
    (hb : ∀ i, ‖v i‖ * |s i - s j| ≤ (η / 2) * h) :
    (∑ i ∈ univ.erase j, ‖v i‖ ^ 2) ≤ η ^ 2 := by
  have aux (a : ℝ) (ha : |a| = 1) (t : Finset J)
      (hjt : ∀ i ∈ t, i ≠ j) (hs : ∀ i ∈ t, 0 ≤ a * (s i - s j)) :
      (∑ i ∈ t, ‖v i‖ ^ 2) ≤ (η / 2) ^ 2 * 2 := by
    let d := fun i => a * (s i - s j) / h
    have hd (i) (hi : i ∈ t) : d i = |s i - s j| / h := by
      dsimp only [d]
      rw [← abs_of_nonneg (hs i hi), abs_mul, ha, one_mul]
    apply half_line_sum t d (fun i => ‖v i‖)
    · intro i hi
      rw [hd i hi, one_le_div hh]
      exact hsep i j (hjt i hi)
    · exact fun i _ => norm_nonneg _
    · intro i _ k _ hik
      dsimp only [d]
      rw [← sub_div, ← mul_sub, sub_sub_sub_cancel_right, abs_div, abs_mul,
        ha, one_mul, abs_of_pos hh, one_le_div hh]
      exact hsep i k hik
    · intro i hi
      rw [hd i hi, ← mul_div_assoc, div_le_iff₀ hh]
      exact hb i
  let t := univ.erase j
  rw [← sum_filter_add_sum_filter_not t (fun i => s j ≤ s i)]
  refine le_trans (add_le_add (aux 1 (by simp) _ ?_ ?_) (aux (-1) (by simp) _ ?_ ?_)) ?_
  · exact fun i hi => (mem_erase.mp (mem_filter.mp hi).1).1
  · intro i hi
    simpa using (mem_filter.mp hi).2
  · exact fun i hi => (mem_erase.mp (mem_filter.mp hi).1).1
  · intro i hi
    simp only [neg_one_mul, neg_nonneg, sub_nonpos]
    exact le_of_not_ge (mem_filter.mp hi).2
  · exact le_of_eq (by ring)

/-- A dimension bound for a family of separated parameters. The columns are
linear images of vectors from one finite-dimensional space. Their off-diagonal
entries are controlled by the inverse parameter separation. -/
theorem separated_card_le {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    [FiniteDimensional 𝕜 E] (s : J → ℝ) (f : E →ₗ[𝕜] EuclideanSpace 𝕜 J) (v : J → E)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hsep : ∀ i j, i ≠ j → 4 * δ / η ≤ |s i - s j|)
    (hdiag : ∀ j, η ≤ ‖f (v j) j‖)
    (hcross : ∀ i j, ‖f (v j) i‖ * |s i - s j| ≤ 2 * δ) :
    Fintype.card J ≤ 2 * finrank 𝕜 E := by
  classical
  apply card_le_twice_of_coordinate f v (fun j => hη.trans_le (hdiag j))
  intro j
  have h := off_diagonal_sum s (f (v j)) (η := η) (h := 4 * δ / η)
    (by positivity) j hsep fun i => (hcross i j).trans_eq (by field_simp; ring)
  rw [EuclideanSpace.norm_sq_eq, ← add_sum_erase _ _ (mem_univ j), two_mul]
  exact add_le_add le_rfl (h.trans (pow_le_pow_left₀ hη.le (hdiag j) _))


/-- Turn a uniform bound on the cardinalities of separated finite subsets of
a set of fields into a finite cover by intervals of a common radius. The set
need be neither bounded nor measurable. -/
theorem finite_interval_cover {S : Set ℝ} {r : ℝ} (hr : 0 < r) {m : ℕ}
    (hcard : ∀ t : Finset ℝ, ↑t ⊆ S →
      (↑t : Set ℝ).Pairwise (fun x y => r ≤ |x - y|) → t.card ≤ m) :
    ∃ t : Finset ℝ, t.card ≤ m ∧ ↑t ⊆ S ∧
      S ⊆ ⋃ x ∈ t, Set.Icc (x - r) (x + r) := by
  classical
  let P := fun k => ∃ t : Finset ℝ, t.card = k ∧ ↑t ⊆ S ∧
    (↑t : Set ℝ).Pairwise (fun x y => r ≤ |x - y|)
  have h0 : P 0 := ⟨∅, by simp⟩
  obtain ⟨t, ht, htS, hsep⟩ := Nat.findGreatest_spec (Nat.zero_le m) h0
  refine ⟨t, hcard t htS hsep, htS, ?_⟩
  intro x hx
  by_contra hmiss
  have hinv (y) (hy : y ∈ t) : r < |x - y| := by
    by_contra! h
    have hxy := abs_le.mp h
    exact hmiss (Set.mem_biUnion hy ⟨by linarith [hxy.1], by linarith [hxy.2]⟩)
  have hnot : x ∉ t := by
    intro h
    have := hinv x h
    simp at this
    exact (not_lt.mpr hr.le) this
  have hnew : (↑(insert x t) : Set ℝ).Pairwise (fun a b => r ≤ |a - b|) := by
    rw [coe_insert]
    exact hsep.insert fun y hy _ =>
      ⟨(hinv y hy).le, by rw [abs_sub_comm]; exact (hinv y hy).le⟩
  have hsub : (↑(insert x t) : Set ℝ) ⊆ S := by
    rw [coe_insert]
    exact Set.insert_subset hx htS
  have hlt : (insert x t).card ≤ Nat.findGreatest P m :=
    Nat.le_findGreatest (hcard _ hsub hnew) ⟨_, rfl, hsub, hnew⟩
  rw [card_insert_of_notMem hnot, ht] at hlt
  exact (Nat.not_succ_le_self _) hlt

end Mbl.Probability

