import Kpz.Singlet.Transfer

/-! # The projection onto the endpoint geodesic (lem:projection)

Vertices of the tree `𝕋_d` are reduced words; the distance of `u` and `v` is
`|u| + |v| - 2 cpl(u, v)` (`tdist`), where `cpl` is the length of the common prefix, the depth of
the confluent. For the geodesic `γ = [o, y]`, the vertex of `γ` nearest to `x` is the prefix of
`y` of length `p(x) = cpl(x, y)` (`projP`), at distance `β(x) = |x| - cpl(x, y)` (`projB`).

(i) `|x| = p(x) + β(x)` and `0 ≤ dist(x, x') - |p(x) - p(x')| ≤ β(x) + β(x')`
(`projP_add_projB`, `tdist_sub_projP`).

(ii) For the walk of a uniform word and `y = x_N`, `β(x_j)` is at most the depth by which the walk
dips below `x_j` after time `j` (`projB_stk_le`), so `P(β(x_j) ≥ k) ≤ (d-1)^{-k}`
(`avg_projB_tail`) and `E β(x_j)^m ≤ Σ_k k^m 2^{-k}` for every `m` (`avg_projB_pow_le`). -/

noncomputable section
open Finset

namespace Kpz.Singlet

open Branch (rr rr_nonneg rr_le_half)

variable {d L : ℕ}

theorem cpl_comm : ∀ u v : List (Fin d), cpl u v = cpl v u
  | a :: u, b :: v => by
    unfold cpl
    by_cases h : a = b
    · subst h; simp [cpl_comm u v]
    · rw [if_neg h, if_neg (Ne.symm h)]
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl

theorem take_eq_take_of_le {u v : List (Fin d)} {m m' : ℕ} (h : u.take m' = v.take m')
    (hm : m ≤ m') : u.take m = v.take m := by
  have e1 : u.take m = (u.take m').take m := by rw [List.take_take, min_eq_left hm]
  have e2 : v.take m = (v.take m').take m := by rw [List.take_take, min_eq_left hm]
  rw [e1, e2, h]

theorem take_cpl_of_le (u v : List (Fin d)) {m : ℕ} (hm : m ≤ cpl u v) : u.take m = v.take m :=
  take_eq_take_of_le (take_cpl u v) hm

/-- Two vertices both above the confluents with `y` share the smaller of the two prefixes. -/
theorem min_cpl_le_cpl (x x' y : List (Fin d)) : min (cpl x y) (cpl x' y) ≤ cpl x x' := by
  apply le_cpl
  · exact (min_le_left _ _).trans (cpl_le_left x y)
  · exact (min_le_right _ _).trans (cpl_le_left x' y)
  · rw [take_cpl_of_le x y (min_le_left _ _), take_cpl_of_le x' y (min_le_right _ _)]

theorem cpl_le_of_lt {x x' y : List (Fin d)} (h : cpl x y < cpl x' y) : cpl x x' ≤ cpl x y := by
  by_contra hc
  push_neg at hc
  have h1 : x.take (cpl x y + 1) = x'.take (cpl x y + 1) := take_cpl_of_le x x' hc
  have h2 : x'.take (cpl x y + 1) = y.take (cpl x y + 1) := take_cpl_of_le x' y h
  have := le_cpl (u := x) (v := y) (m := cpl x y + 1) (hc.trans_le (cpl_le_left x x'))
    (h.trans_le (cpl_le_right x' y)) (h1.trans h2)
  omega

/-- If the two vertices leave the geodesic `[o, y]` at different depths, their confluent is the
higher of the two exit points. -/
theorem cpl_eq_min_of_ne {x x' y : List (Fin d)} (h : cpl x y ≠ cpl x' y) :
    cpl x x' = min (cpl x y) (cpl x' y) := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [min_eq_left h.le]
    exact le_antisymm (cpl_le_of_lt h) (by have := min_cpl_le_cpl x x' y; omega)
  · rw [min_eq_right h.le]
    rw [cpl_comm x x']
    exact le_antisymm (cpl_le_of_lt h) (by have := min_cpl_le_cpl x' x y; omega)

/-- The distance of two vertices of the tree given by reduced words. -/
def tdist (u v : List (Fin d)) : ℕ := u.length + v.length - 2 * cpl u v

theorem tdist_eq (u v : List (Fin d)) :
    (tdist u v : ℤ) = u.length + v.length - 2 * cpl u v := by
  have := cpl_le_left u v
  have := cpl_le_right u v
  unfold tdist; omega

theorem tdist_comm (u v : List (Fin d)) : tdist u v = tdist v u := by
  unfold tdist; rw [cpl_comm]; omega

/-- The depth `p(x)` of the vertex of the geodesic `[o, y]` nearest to `x`. -/
def projP (y x : List (Fin d)) : ℕ := cpl x y

/-- The distance `β(x)` from `x` to the geodesic `[o, y]`. -/
def projB (y x : List (Fin d)) : ℕ := x.length - cpl x y

/-- **lem:projection (i)**, first part: `|x| = p(x) + β(x)`. -/
theorem projP_add_projB (y x : List (Fin d)) : projP y x + projB y x = x.length := by
  have := cpl_le_left x y
  unfold projP projB; omega

/-- **lem:projection (i)**: `0 ≤ dist(x, x') - |p(x) - p(x')| ≤ β(x) + β(x')`. -/
theorem tdist_sub_projP (y x x' : List (Fin d)) :
    0 ≤ (tdist x x' : ℤ) - |(projP y x : ℤ) - projP y x'| ∧
      (tdist x x' : ℤ) - |(projP y x : ℤ) - projP y x'| ≤ projB y x + projB y x' := by
  have h1 := cpl_le_left x y
  have h2 := cpl_le_left x' y
  have h3 := cpl_le_left x x'
  have h4 := cpl_le_right x x'
  have hm := min_cpl_le_cpl x x' y
  rw [tdist_eq]
  unfold projP projB
  push_cast [h1, h2]
  by_cases he : cpl x y = cpl x' y
  · rw [he, sub_self, abs_zero]
    rw [he] at hm h1
    constructor
    · simp only [min_self] at hm; omega
    · simp only [min_self] at hm; omega
  · have hc := cpl_eq_min_of_ne he
    rcases lt_or_gt_of_ne he with hl | hl
    · rw [min_eq_left hl.le] at hc
      have hl' : (cpl x y : ℤ) < cpl x' y := by exact_mod_cast hl
      rw [abs_of_neg (sub_neg.2 hl')]
      constructor <;> omega
    · rw [min_eq_right hl.le] at hc
      have hl' : (cpl x' y : ℤ) < cpl x y := by exact_mod_cast hl
      rw [abs_of_pos (sub_pos.2 hl')]
      constructor <;> omega

/-- The consequence used for the depth difference: `|dist(x, x') - ||x| - |x'||| ≤ 2(β(x) + β(x'))`. -/
theorem abs_tdist_sub_le (y x x' : List (Fin d)) :
    |(tdist x x' : ℤ) - (|(x.length : ℤ) - x'.length|)| ≤ 2 * (projB y x + projB y x') := by
  obtain ⟨h1, h2⟩ := tdist_sub_projP y x x'
  have e1 := projP_add_projB y x
  have e2 := projP_add_projB y x'
  have e1' : (projP y x : ℤ) + projB y x = x.length := by exact_mod_cast e1
  have e2' : (projP y x' : ℤ) + projB y x' = x'.length := by exact_mod_cast e2
  rcases le_total (projP y x : ℤ) (projP y x') with h3 | h3 <;>
  rcases le_total (x.length : ℤ) x'.length with h4 | h4 <;>
  simp only [abs_of_nonneg (sub_nonneg.2 h3), abs_of_nonpos (sub_nonpos.2 h3),
    abs_of_nonneg (sub_nonneg.2 h4), abs_of_nonpos (sub_nonpos.2 h4)] at h1 h2 ⊢ <;>
  rw [abs_le] <;> constructor <;> omega

/-! ### (ii): the distance to the endpoint geodesic along the walk -/

/-- The common prefix of `x_n` and `x_{n+k}` contains the lowest vertex visited in between. -/
theorem minDepth_le_cpl (w : Config d L) (n k : ℕ) :
    minDepth w n k ≤ cpl (stk w n) (stk w (n + k)) :=
  le_cpl (minDepth_le_dep w n k) (minDepth_le w n le_rfl) (take_minDepth w n k le_rfl).symm

/-- `β(x_j) ≤ |x_j| - min_{j ≤ l ≤ N} |x_l|` for the geodesic `[o, x_N]`. -/
theorem projB_stk_le (w : Config d L) {j N : ℕ} (hjN : j ≤ N) :
    projB (stk w N) (stk w j) ≤ dep w j - minDepth w j (N - j) := by
  have := minDepth_le_cpl w j (N - j)
  rw [show j + (N - j) = N by omega] at this
  unfold projB; unfold dep; omega

/-- **lem:projection (ii)**: under the uniform law, `P(β(x_j) ≥ k) ≤ (d-1)^{-k}` for `k ≥ 1`
(the walk has to come back `k` levels below `x_j`). -/
theorem avg_projB_tail (hd : 3 ≤ d) {j N : ℕ} (hjN : j ≤ N) (hN : N ≤ L) {k : ℕ} (hk : 1 ≤ k) :
    avg (fun w : Config d L => if k ≤ projB (stk w N) (stk w j) then (1 : ℝ) else 0) ≤
      rr d ^ k := by
  refine le_trans (avg_mono fun w => ?_) (avg_dip_tail hd (n := j) (k := N - j) (by omega) hk)
  have h1 := projB_stk_le w hjN
  have h2 := minDepth_le_dep w j (N - j)
  split_ifs with ha hb <;> first | exact le_rfl | (exfalso; omega) | norm_num

/-- The constant `Σ_{k ≥ 1} k^m 2^{-k}`. -/
def powGeom (m : ℕ) : ℝ := ∑' k : ℕ, ((k : ℝ) + 1) ^ m * (1 / 2) ^ (k + 1)

theorem summable_powGeom (m : ℕ) :
    Summable fun k : ℕ => ((k : ℝ) + 1) ^ m * (1 / 2 : ℝ) ^ (k + 1) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one m (r := (1 / 2 : ℝ)) (by norm_num)
  have h2 := (summable_nat_add_iff 1).2 h
  refine h2.congr fun k => ?_
  push_cast; ring

theorem powGeom_nonneg (m : ℕ) : 0 ≤ powGeom m :=
  tsum_nonneg fun k => by positivity

theorem powGeom_zero : powGeom 0 = 1 := by
  unfold powGeom
  simp only [pow_zero, one_mul, pow_succ]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- **lem:projection (ii)**, moments: `E β(x_j)^m ≤ Σ_{k ≥ 1} k^m 2^{-k}`. -/
theorem avg_projB_pow_le (hd : 3 ≤ d) {j N : ℕ} (hjN : j ≤ N) (hN : N ≤ L) (m : ℕ) :
    avg (fun w : Config d L => ((projB (stk w N) (stk w j) : ℕ) : ℝ) ^ m) ≤ powGeom m := by
  have hr0 := rr_nonneg (show 2 ≤ d by omega)
  have hr1 := rr_le_half hd
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp only [pow_zero, powGeom_zero]; rw [avg_const (by omega)]
  -- β^m ≤ Σ_{k < N} (k+1)^m 1{k+1 ≤ β}
  have hpt : ∀ w : Config d L, ((projB (stk w N) (stk w j) : ℕ) : ℝ) ^ m ≤
      ∑ k ∈ range N, ((k : ℝ) + 1) ^ m *
        (if k + 1 ≤ projB (stk w N) (stk w j) then (1 : ℝ) else 0) := by
    intro w
    set b := projB (stk w N) (stk w j) with hb
    have hbN : b ≤ N := by
      have := length_stk_le w j
      unfold projB at hb; omega
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · rw [h0]; simp only [Nat.cast_zero, zero_pow hm.ne']
      exact sum_nonneg fun k _ => by positivity
    · have hsub : ({b - 1} : Finset ℕ) ⊆ range N := by
        intro k hk; simp at hk; simp; omega
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by positivity)
      rw [Finset.sum_singleton, if_pos (by omega)]
      rw [show ((b - 1 : ℕ) : ℝ) + 1 = b by push_cast [Nat.cast_sub h0]; ring, mul_one]
  refine (avg_mono hpt).trans ?_
  rw [avg_sum]
  have h1 : ∀ k ∈ range N, avg (fun w : Config d L => ((k : ℝ) + 1) ^ m *
      (if k + 1 ≤ projB (stk w N) (stk w j) then (1 : ℝ) else 0)) ≤
        ((k : ℝ) + 1) ^ m * (1 / 2) ^ (k + 1) := by
    intro k _
    rw [avg_mul_left]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (avg_projB_tail hd hjN hN (by omega)).trans (pow_le_pow_left₀ hr0 hr1 _)
  refine (Finset.sum_le_sum h1).trans ?_
  exact (summable_powGeom m).sum_le_tsum _ (fun k _ => by positivity)

end Kpz.Singlet
