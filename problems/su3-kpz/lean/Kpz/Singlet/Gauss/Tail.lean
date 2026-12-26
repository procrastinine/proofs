import Kpz.Singlet.Gauss.GaussProfile

/-!
# Tails of the height function

The height function `h_t(r) = Σ_x |r - x| c_t(x)` of a Noether charge of the singlet-projector chain is close to
`|r|` when `|r|` is much larger than `√t`: for every `k ≥ 1` (lem:profile-tail (ii), `exists_height_tail`)

  `|h_t(r) - |r|| ≤ C (n+1)^k / |r|^{2k-1}`

on the open chain of `2n` sites. Up to an exponentially small error, `h_t(r)` is the mean of `g(dist(x_{n+r}, x'_n))`
with a function `g` that is linear up to a constant and an exponentially small term, and `|r|` is the mean of
`g(dist(x_{n+r}, x_n))`. When `r` is large, the walk `w` is at the time `n + r` usually far above both `x_n` and `x'_n`
on the way to the common end `y`. Then the two distances differ by the change of `|x| - 2 cpl(x, y)`, a function
of the vertex and the end, whose mean is the same for the two walks. On the remaining event
(`badTail`) the triangle inequality bounds the difference by `dist(x_n, x'_n)`.
-/

noncomputable section

open Filter Topology MeasureTheory Kpz.Setting Kpz.Rows Kpz.TraceState Matrix
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Singlet

open Branch (chi chi_nonneg rr rr_nonneg rr_le_half)

variable {d L : ℕ} [NeZero d]

/-! ### The gain of depth after a given time -/

omit [NeZero d] in
/-- `E (2/3)^{|x_{n+k}| - |x_n|} ≤ (17/18)^k`. -/
theorem avg_dep_gain (hd : 3 ≤ d) (n : ℕ) : ∀ k, n + k ≤ L →
    avg (fun w : Config d L => (3 / 2 : ℝ) ^ dep w n * (2 / 3 : ℝ) ^ dep w (n + k)) ≤ (17 / 18) ^ k := by
  have hd0 : 0 < d := by omega
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hdne : (d : ℝ) ≠ 0 := by positivity
  intro k
  induction k with
  | zero =>
    intro _
    have e : ∀ w : Config d L, (3 / 2 : ℝ) ^ dep w n * (2 / 3 : ℝ) ^ dep w (n + 0) = 1 := fun w => by
      rw [add_zero, ← mul_pow]; norm_num
    simp only [e, pow_zero]
    rw [avg_const hd0]
  | succ k ih =>
    intro hk
    rw [avg_update hd0 ⟨n + k, by omega⟩]
    have hup : ∀ (w : Config d L) a, (3 / 2 : ℝ) ^ dep (Function.update w ⟨n + k, by omega⟩ a) n *
        (2 / 3 : ℝ) ^ dep (Function.update w ⟨n + k, by omega⟩ a) (n + (k + 1)) =
          (3 / 2 : ℝ) ^ dep w n * (2 / 3 : ℝ) ^ (push (stk w (n + k)) a).length := fun w a => by
      rw [dep_update_of_le w (by simp) a, dep, dep, ← add_assoc, stk_update_succ]
    have hstep : ∀ w : Config d L, (∑ a, (3 / 2 : ℝ) ^ dep (Function.update w ⟨n + k, by omega⟩ a) n *
        (2 / 3 : ℝ) ^ dep (Function.update w ⟨n + k, by omega⟩ a) (n + (k + 1))) / d ≤
          (17 / 18 : ℝ) * ((3 / 2 : ℝ) ^ dep w n * (2 / 3 : ℝ) ^ dep w (n + k)) := fun w => by
      rw [Finset.sum_congr rfl fun a _ => hup w a, ← Finset.mul_sum, sum_push_length fun m => (2 / 3 : ℝ) ^ m]
      have h0 : (0 : ℝ) ≤ (3 / 2) ^ dep w n := by positivity
      rw [mul_div_assoc, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ h0
      change _ ≤ 17 / 18 * (2 / 3 : ℝ) ^ (stk w (n + k)).length
      split_ifs with h
      · rw [h, List.length_nil, pow_zero, pow_one, mul_div_cancel_left₀ _ hdne]; norm_num
      · obtain ⟨m, hm⟩ : ∃ m, (stk w (n + k)).length = m + 1 := by
          have : (stk w (n + k)).length ≠ 0 := by simpa using h
          exact ⟨(stk w (n + k)).length - 1, by omega⟩
        rw [hm, show m + 1 - 1 = m by omega, div_le_iff₀ (by positivity : (0 : ℝ) < d)]
        have hp : (0 : ℝ) ≤ (2 / 3) ^ m := by positivity
        have e1 : (2 / 3 : ℝ) ^ (m + 1 + 1) = (2 / 3) ^ m * (4 / 9) := by ring
        have e2 : (2 / 3 : ℝ) ^ (m + 1) = (2 / 3) ^ m * (2 / 3) := by ring
        rw [e1, e2]
        nlinarith
    refine (avg_mono hstep).trans ?_
    rw [avg_mul_left, pow_succ, mul_comm ((17 / 18 : ℝ) ^ k)]
    exact mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)

omit [NeZero d] in
/-- The walk is rarely less than `m` levels above its position `k` steps before. -/
theorem avg_dep_gain_tail (hd : 3 ≤ d) {n k : ℕ} (h : n + k ≤ L) (m : ℕ) :
    avg (fun w : Config d L => if dep w (n + k) < dep w n + m then (1 : ℝ) else 0) ≤
      (3 / 2) ^ m * (17 / 18) ^ k := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (avg_dep_gain (L := L) hd n k h) (by positivity))
  rw [← avg_mul_left]
  refine avg_mono fun w => ?_
  split_ifs with hw
  · obtain ⟨i, hi⟩ : ∃ i, m + dep w n = dep w (n + k) + i := ⟨m + dep w n - dep w (n + k), by omega⟩
    rw [← mul_assoc, ← pow_add, hi, pow_add, mul_right_comm, ← mul_pow]
    norm_num
    exact one_le_pow₀ (by norm_num)
  · positivity

/-! ### Two distances from a far vertex -/

omit [NeZero d] in
/-- If `x` is not deeper than the confluent of `z` and `y`, then `x` has the same confluent with both. -/
lemma cpl_eq_of_long {x y z : List (Fin d)} (h : x.length ≤ cpl z y) : cpl z x = cpl y x := by
  have h1 := min_cpl_le_cpl x z y
  have h2 := min_cpl_le_cpl x y z
  have h3 := cpl_le_left x y
  have h4 := cpl_le_left x z
  rw [cpl_comm y z] at h2
  rw [cpl_comm z x, cpl_comm y x]
  omega

/-- The part of the distance from a far vertex that depends on `x` and the end `y` only. -/
def endPart (y x : List (Fin d)) : ℝ := (x.length : ℝ) - 2 * cpl y x

omit [NeZero d] in
lemma tdist_cast (u v : List (Fin d)) : (tdist u v : ℝ) = u.length + v.length - 2 * cpl u v := by
  have h := tdist_eq u v
  have h' : ((tdist u v : ℤ) : ℝ) = ((u.length + v.length - 2 * cpl u v : ℤ) : ℝ) := by rw [h]
  push_cast at h'
  exact h'

omit [NeZero d] in
/-- The two parts differ by at most the distance of the two vertices. -/
lemma abs_endPart_sub_le (y x x' : List (Fin d)) : |endPart y x' - endPart y x| ≤ tdist x x' := by
  have h1 := min_cpl_le_cpl x x' y
  have h2 := min_cpl_le_cpl x y x'
  have h3 := min_cpl_le_cpl x' y x
  have a1 := cpl_le_left x y
  have a2 := cpl_le_left x' y
  have a3 := cpl_le_left x x'
  have a4 := cpl_le_right x x'
  rw [cpl_comm y x'] at h2
  rw [cpl_comm y x, cpl_comm x' x] at h3
  rw [tdist_cast, endPart, endPart, cpl_comm y x, cpl_comm y x']
  have b1 : (cpl x y : ℝ) ≤ x.length := by exact_mod_cast a1
  have b2 : (cpl x' y : ℝ) ≤ x'.length := by exact_mod_cast a2
  have b3 : (cpl x x' : ℝ) ≤ x.length := by exact_mod_cast a3
  have b4 : (cpl x x' : ℝ) ≤ x'.length := by exact_mod_cast a4
  have c2 : (cpl x x' : ℝ) ≤ cpl x y ∨ (cpl x' y : ℝ) ≤ cpl x y := by
    rcases min_le_iff.1 h2 with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  have c3 : (cpl x x' : ℝ) ≤ cpl x' y ∨ (cpl x y : ℝ) ≤ cpl x' y := by
    rcases min_le_iff.1 h3 with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  rw [abs_le]
  constructor
  · rcases c2 with h | h <;> rcases c3 with h' | h' <;> linarith
  · rcases c2 with h | h <;> rcases c3 with h' | h' <;> linarith

omit [NeZero d] in
/-- The triangle inequality for a third vertex. -/
lemma abs_tdist_sub_tdist_le (z x x' : List (Fin d)) : |(tdist z x' : ℝ) - tdist z x| ≤ tdist x x' := by
  have h := abs_endPart_sub_le z x x'
  rw [tdist_cast z, tdist_cast z]
  refine le_trans (le_of_eq (congrArg abs ?_)) h
  unfold endPart; ring

omit [NeZero d] in
/-- `g(M) = M/v - c(1 - r^M)`, so `g` is linear up to a constant and an exponentially small term. -/
lemma abs_gl_sub_le (hd : 3 ≤ d) (M : ℕ) :
    |Colour.gl d M - ((M : ℝ) / vel d - 2 * rr d / (1 - rr d) ^ 2)| ≤ 4 * (1 / 2) ^ M := by
  have hr0 := rr_nonneg (show 2 ≤ d by omega)
  have hrh := rr_le_half hd
  have hr1 : rr d < 1 := lt_of_le_of_lt hrh (by norm_num)
  have h1 : 0 < 1 - rr d := by linarith
  unfold Colour.gl
  rw [Colour.gl_eq hr1, one_add_rr_div hd, ← div_eq_mul_one_div]
  have e : (M : ℝ) / vel d - 2 * rr d * (1 - rr d ^ M) / (1 - rr d) ^ 2 -
      ((M : ℝ) / vel d - 2 * rr d / (1 - rr d) ^ 2) = 2 * rr d / (1 - rr d) ^ 2 * rr d ^ M := by
    field_simp; ring
  have h2 : 2 * rr d / (1 - rr d) ^ 2 ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  rw [e, abs_of_nonneg (by positivity)]
  exact mul_le_mul h2 (pow_le_pow_left₀ hr0 hrh M) (by positivity) (by norm_num)

/-- The event that the walk is not far enough above the two vertices at the cut, as a sum of indicators. -/
def badTail (ρ n j : ℕ) (w w' : Config d L) : ℝ :=
  (if dep w j < dep w n + 3 * ρ then (1 : ℝ) else 0) + (if ρ + 1 ≤ projB (stk w L) (stk w j) then (1 : ℝ) else 0) +
    (if ((ρ : ℝ) + 1) ≤ |(dep w' n : ℝ) - dep w n| then (1 : ℝ) else 0)

omit [NeZero d] in
lemma badTail_nonneg (ρ n j : ℕ) (w w' : Config d L) : 0 ≤ badTail ρ n j w w' := by
  unfold badTail; split_ifs <;> norm_num

omit [NeZero d] in
/-- **Two distances from a far vertex.** For walks with the same end, the change of `g(dist(x_j, ·))` between `x_n`
and `x'_n` is the change of a function of the vertex and the end alone, unless the walk is not far above the two
vertices at time `j`. -/
lemma abs_gl_change_le (hd : 3 ≤ d) {w w' : Config d L} (he : stk w L = stk w' L) (ρ n j : ℕ) :
    |Colour.gl d (tdist (stk w j) (stk w' n)) - Colour.gl d (tdist (stk w j) (stk w n)) -
        (vel d)⁻¹ * (endPart (stk w' L) (stk w' n) - endPart (stk w L) (stk w n))| ≤
      8 * (1 / 2) ^ ρ + 14 * ((tdist (stk w n) (stk w' n) : ℝ) + 1) * badTail ρ n j w w' := by
  have hv3 := vel_ge_third hd
  have hv : 0 < vel d := by linarith
  have hvi : (vel d)⁻¹ ≤ 3 := by rw [inv_le_comm₀ hv (by norm_num)]; linarith
  have hvi0 : 0 < (vel d)⁻¹ := inv_pos.2 hv
  rw [← he]
  obtain ⟨y, hy⟩ : ∃ y, y = stk w L := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = stk w j := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = stk w n := ⟨_, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x', x' = stk w' n := ⟨_, rfl⟩
  have hdz : dep w j = z.length := by rw [hz]; rfl
  have hdx : dep w n = x.length := by rw [hx]; rfl
  have hdx' : dep w' n = x'.length := by rw [hx']; rfl
  have hT : (0 : ℝ) ≤ tdist x x' := Nat.cast_nonneg _
  have hb0 := badTail_nonneg ρ n j w w'
  rw [← hy, ← hz, ← hx, ← hx']
  by_cases hB : 1 ≤ badTail ρ n j w w'
  · -- the bad event
    have g1 := abs_gl_sub_le hd (tdist z x')
    have g2 := abs_gl_sub_le hd (tdist z x)
    have g3 := abs_tdist_sub_tdist_le z x x'
    have g4 := abs_endPart_sub_le y x x'
    have p1 : (1 / 2 : ℝ) ^ tdist z x' ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have p2 : (1 / 2 : ℝ) ^ tdist z x ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have g5 : |(vel d)⁻¹ * ((tdist z x' : ℝ) - tdist z x)| ≤ 3 * tdist x x' := by
      rw [abs_mul, abs_of_pos hvi0]
      exact mul_le_mul hvi g3 (abs_nonneg _) (by norm_num)
    have g6 : |(vel d)⁻¹ * (endPart y x' - endPart y x)| ≤ 3 * tdist x x' := by
      rw [abs_mul, abs_of_pos hvi0]
      exact mul_le_mul hvi g4 (abs_nonneg _) (by norm_num)
    have e1 : (vel d)⁻¹ * ((tdist z x' : ℝ) - tdist z x) = (tdist z x' : ℝ) / vel d - (tdist z x : ℝ) / vel d := by
      field_simp
    rw [e1] at g5
    have h1 : ((tdist x x' : ℝ) + 1) ≤ ((tdist x x' : ℝ) + 1) * badTail ρ n j w w' :=
      le_mul_of_one_le_right (by positivity) hB
    have h2 : (0 : ℝ) ≤ 8 * (1 / 2) ^ ρ := by positivity
    rw [abs_le] at g1 g2 g5 g6 ⊢
    constructor <;> nlinarith
  · -- the good event
    rw [not_le] at hB
    have hB' := hB
    unfold badTail at hB'
    have b1 : ¬ dep w j < dep w n + 3 * ρ := fun h => by
      rw [ite_eq_left h] at hB'; split_ifs at hB' <;> linarith
    have b2 : ¬ ρ + 1 ≤ projB (stk w L) (stk w j) := fun h => by
      rw [ite_eq_left h] at hB'; split_ifs at hB' <;> linarith
    have b3 : ¬ ((ρ : ℝ) + 1) ≤ |(dep w' n : ℝ) - dep w n| := fun h => by
      rw [ite_eq_left h] at hB'; split_ifs at hB' <;> linarith
    rw [hdz, hdx] at b1
    rw [← hy, ← hz] at b2
    rw [hdx, hdx'] at b3
    have b4 : x'.length ≤ x.length + ρ := by
      rw [not_le] at b3
      have h1 := (le_abs_self ((x'.length : ℝ) - x.length)).trans_lt b3
      have h2 : (x'.length : ℝ) < x.length + ρ + 1 := by linarith
      have h3 : x'.length < x.length + ρ + 1 := by exact_mod_cast h2
      omega
    unfold projB at b2
    have b5 := cpl_le_left z y
    have c1 : x.length + ρ ≤ cpl z y := by omega
    have c2 : x'.length + ρ ≤ cpl z y := by omega
    have e1 := cpl_eq_of_long (x := x) (y := y) (z := z) (by omega)
    have e2 := cpl_eq_of_long (x := x') (y := y) (z := z) (by omega)
    have a1 := cpl_le_right z x
    have a2 := cpl_le_right z x'
    have d1 : ρ ≤ tdist z x := by unfold tdist; omega
    have d2 : ρ ≤ tdist z x' := by unfold tdist; omega
    have g1 := abs_gl_sub_le hd (tdist z x')
    have g2 := abs_gl_sub_le hd (tdist z x)
    have p1 : (1 / 2 : ℝ) ^ tdist z x' ≤ (1 / 2) ^ ρ := pow_le_pow_of_le_one (by norm_num) (by norm_num) d2
    have p2 : (1 / 2 : ℝ) ^ tdist z x ≤ (1 / 2) ^ ρ := pow_le_pow_of_le_one (by norm_num) (by norm_num) d1
    have e3 : (vel d)⁻¹ * (endPart y x' - endPart y x) = (tdist z x' : ℝ) / vel d - (tdist z x : ℝ) / vel d := by
      rw [tdist_cast, tdist_cast, e1, e2]; unfold endPart; field_simp; ring
    rw [e3]
    have h1 : 0 ≤ 14 * ((tdist x x' : ℝ) + 1) * badTail ρ n j w w' := by positivity
    rw [abs_le] at g1 g2 ⊢
    constructor <;> linarith

/-! ### Means -/

lemma pow_mul_half_le (m i : ℕ) : ((i : ℝ) + 1) ^ m * (1 / 2) ^ i ≤ 2 * powGeom m := by
  have h := (summable_powGeom m).le_tsum i fun j _ => by positivity
  rw [pow_succ] at h
  unfold powGeom
  linarith

omit [NeZero d] in
/-- The probability of the bad event. -/
lemma exists_badTail_le (hd : 3 ≤ d) (k : ℕ) (hk : 1 ≤ k) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n ρ r : ℕ) (t : ℝ), r ≤ n →
    48 * ρ ≤ r → pairAvg (d := d) (L := 2 * n) t (badTail ρ n (n + r)) ≤
      2 * (1 / 2) ^ ρ + C * ((n : ℝ) + 1) ^ k / ((ρ : ℝ) + 1) ^ (2 * k) := by
  have hd0 : 0 < d := by omega
  obtain ⟨C1, hC1, h1⟩ := pairAvg_depDiff_rpow_le (d := d) (by omega) (s := ((2 * k : ℕ) : ℝ))
    (by exact_mod_cast (by omega : 0 < 2 * k))
  refine ⟨C1, hC1, fun n ρ r t hr hρ => ?_⟩
  unfold badTail
  rw [pairAvg_add, pairAvg_add, pairAvg_fst t fun w : Config d (2 * n) =>
      if dep w (n + r) < dep w n + 3 * ρ then (1 : ℝ) else 0,
    pairAvg_fst t fun w : Config d (2 * n) => if ρ + 1 ≤ projB (stk w (2 * n)) (stk w (n + r)) then (1 : ℝ) else 0]
  have a1 := avg_dep_gain_tail (L := 2 * n) hd (n := n) (k := r) (by omega) (3 * ρ)
  have a2 := avg_projB_tail (L := 2 * n) hd (j := n + r) (N := 2 * n) (by omega) le_rfl (k := ρ + 1) (by omega)
  have b1 : (3 / 2 : ℝ) ^ (3 * ρ) * (17 / 18) ^ r ≤ (1 / 2) ^ ρ := by
    calc (3 / 2 : ℝ) ^ (3 * ρ) * (17 / 18) ^ r ≤ (3 / 2) ^ (3 * ρ) * (17 / 18) ^ (48 * ρ) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hρ) (by positivity)
      _ = ((3 / 2) ^ 3 * (17 / 18) ^ 48) ^ ρ := by rw [pow_mul, pow_mul, ← mul_pow]
      _ ≤ (1 / 2) ^ ρ := pow_le_pow_left₀ (by positivity) (by norm_num) ρ
  have b2 : rr d ^ (ρ + 1) ≤ (1 / 2) ^ ρ := by
    have hr0 := rr_nonneg (show 2 ≤ d by omega)
    have hrh := rr_le_half hd
    calc rr d ^ (ρ + 1) ≤ (1 / 2) ^ (ρ + 1) := pow_le_pow_left₀ hr0 hrh _
      _ ≤ (1 / 2) ^ ρ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have b3 : pairAvg (d := d) (L := 2 * n) t
      (fun w w' => if ((ρ : ℝ) + 1) ≤ |(dep w' n : ℝ) - dep w n| then (1 : ℝ) else 0) ≤
        C1 * ((n : ℝ) + 1) ^ k / ((ρ : ℝ) + 1) ^ (2 * k) := by
    have h2 := h1 (2 * n) t n (by omega)
    have h3 : pairAvg (d := d) (L := 2 * n) t
        (fun w w' => if ((ρ : ℝ) + 1) ≤ |(dep w' n : ℝ) - dep w n| then (1 : ℝ) else 0) ≤
        pairAvg (d := d) (L := 2 * n) t (fun w w' => (((ρ : ℝ) + 1) ^ (2 * k))⁻¹ *
          |(dep w' n : ℝ) - dep w n| ^ ((2 * k : ℕ) : ℝ)) := by
      refine pairAvg_mono t fun w w' => ?_
      rw [Real.rpow_natCast]
      split_ifs with h
      · rw [← div_eq_inv_mul, one_le_div (by positivity)]
        exact pow_le_pow_left₀ (by positivity) h _
      · positivity
    refine h3.trans ?_
    rw [pairAvg_mul_left, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left (h2.trans (le_of_eq ?_)) (by positivity)
    rw [← Real.rpow_natCast]; congr 2; push_cast; ring
  linarith

omit [NeZero d] in
/-- **The mean height does not feel the evolution far from the cut.** -/
theorem exists_gl_change_le (hd : 3 ≤ d) (k : ℕ) (hk : 1 ≤ k) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n r : ℕ) (t : ℝ), 1 ≤ r → r ≤ n →
    |pairAvg (d := d) (L := 2 * n) t (fun w w' => Colour.gl d (tdist (stk w (n + r)) (stk w' n))) -
      avg (fun w : Config d (2 * n) => Colour.gl d (tdist (stk w (n + r)) (stk w n)))| ≤
        C * ((n : ℝ) + 1) ^ k / (r : ℝ) ^ (2 * k - 1) := by
  have hd0 : 0 < d := by omega
  obtain ⟨C₁, hC₁, h₁⟩ := exists_tdist_pow_le (d := d) hd (2 * k)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_badTail_le (d := d) hd k hk
  have hG := powGeom_nonneg (2 * k)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 48 ^ (2 * k) * (2 * powGeom (2 * k)) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  refine ⟨8 * B + 14 * (3 * C₁ + 2 * B + 48 ^ (2 * k) * C₂), by positivity, fun n r t hr hrn => ?_⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = r / 48 := ⟨_, rfl⟩
  have hρ1 : 48 * ρ ≤ r := by omega
  have hρ2 : r ≤ 48 * (ρ + 1) := by omega
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hρ3 : (r : ℝ) ≤ 48 * ((ρ : ℝ) + 1) := by exact_mod_cast hρ2
  have hhalf : (1 / 2 : ℝ) ^ ρ ≤ B / (r : ℝ) ^ (2 * k) := by
    rw [le_div_iff₀ (by positivity), hB]
    calc (1 / 2 : ℝ) ^ ρ * (r : ℝ) ^ (2 * k) ≤ (1 / 2 : ℝ) ^ ρ * (48 * ((ρ : ℝ) + 1)) ^ (2 * k) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hρ3 _) (by positivity)
      _ = 48 ^ (2 * k) * (((ρ : ℝ) + 1) ^ (2 * k) * (1 / 2) ^ ρ) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_mul_half_le _ _) (by positivity)
  -- the function of the vertex and the end has the same mean for both walks
  have hE : pairAvg (d := d) (L := 2 * n) t (fun w w' => (vel d)⁻¹ *
      (endPart (stk w' (2 * n)) (stk w' n) - endPart (stk w (2 * n)) (stk w n))) = 0 := by
    rw [pairAvg_mul_left]
    have e : pairAvg (d := d) (L := 2 * n) t (fun w w' =>
        endPart (stk w' (2 * n)) (stk w' n) - endPart (stk w (2 * n)) (stk w n)) =
        pairAvg (d := d) (L := 2 * n) t (fun w w' =>
          endPart (stk w' (2 * n)) (stk w' n) + (-1) * endPart (stk w (2 * n)) (stk w n)) := by
      congr 1; funext w w'; ring
    rw [e, pairAvg_add, pairAvg_mul_left, pairAvg_snd t fun w : Config d (2 * n) => endPart (stk w (2 * n)) (stk w n),
      pairAvg_fst t fun w : Config d (2 * n) => endPart (stk w (2 * n)) (stk w n)]
    ring
  have h3 : |pairAvg (d := d) (L := 2 * n) t (fun w w' => Colour.gl d (tdist (stk w (n + r)) (stk w' n))) -
      avg (fun w : Config d (2 * n) => Colour.gl d (tdist (stk w (n + r)) (stk w n)))| ≤
      pairAvg (d := d) (L := 2 * n) t (fun w w' => 8 * (1 / 2) ^ ρ + 14 *
        (3 * (((r : ℝ) ^ (2 * k - 1))⁻¹ * ((tdist (stk w n) (stk w' n) : ℝ) + 1) ^ (2 * k)) +
          r * badTail ρ n (n + r) w w')) := by
    rw [← pairAvg_fst t fun w : Config d (2 * n) => Colour.gl d (tdist (stk w (n + r)) (stk w n)),
      show ∀ a b : ℝ, a - b = a - (b + 0) from fun a b => by ring, ← hE, ← pairAvg_add]
    refine (abs_pairAvg_sub_le _ _ _).trans (pairAvg_mono_of_end t fun w w' he => ?_)
    rw [← sub_sub]
    refine (abs_gl_change_le hd he ρ n (n + r)).trans (add_le_add_right ?_ _)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (tdist (stk w n) (stk w' n) : ℝ) + 1 := ⟨_, rfl⟩
    have hx0 : 0 ≤ x := by rw [hx]; positivity
    have b0 := badTail_nonneg ρ n (n + r) w w'
    have b3 : badTail ρ n (n + r) w w' ≤ 3 := by unfold badTail; split_ifs <;> norm_num
    rw [← hx]
    rcases le_total x r with h | h
    · have := mul_le_mul_of_nonneg_right h b0
      have h4 : 0 ≤ 3 * (((r : ℝ) ^ (2 * k - 1))⁻¹ * x ^ (2 * k)) := by positivity
      linarith
    · have h4 : x ≤ ((r : ℝ) ^ (2 * k - 1))⁻¹ * x ^ (2 * k) := by
        rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        calc x * (r : ℝ) ^ (2 * k - 1) ≤ x * x ^ (2 * k - 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le h _) hx0
          _ = x ^ (2 * k) := by rw [← pow_succ']; congr 1; omega
      have h5 := mul_le_mul_of_nonneg_left b3 hx0
      have h6 : 0 ≤ (r : ℝ) * badTail ρ n (n + r) w w' := by positivity
      linarith
  refine h3.trans ?_
  rw [pairAvg_add, pairAvg_const hd0, pairAvg_mul_left, pairAvg_add, pairAvg_mul_left, pairAvg_mul_left,
    pairAvg_mul_left]
  have m1 := h₁ n t
  have m2 := h₂ n ρ r t hrn hρ1
  have e1 : ((n : ℝ) + 1) ^ (((2 * k : ℕ) : ℝ) / 2) = ((n : ℝ) + 1) ^ k := by
    rw [← Real.rpow_natCast]; congr 1; push_cast; ring
  rw [e1] at m1
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ((n : ℝ) + 1) ^ k / (r : ℝ) ^ (2 * k - 1) := ⟨_, rfl⟩
  have hN1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ k := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have er : (r : ℝ) ^ (2 * k) = r * (r : ℝ) ^ (2 * k - 1) := by rw [← pow_succ']; congr 1; omega
  have hSr : 1 / (r : ℝ) ^ (2 * k - 1) ≤ S := by rw [hS]; gcongr
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have k1 : r * (1 / 2 : ℝ) ^ ρ ≤ B * S := by
    calc r * (1 / 2 : ℝ) ^ ρ ≤ r * (B / (r : ℝ) ^ (2 * k)) := mul_le_mul_of_nonneg_left hhalf hr0.le
      _ = B * (1 / (r : ℝ) ^ (2 * k - 1)) := by rw [er]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hSr hB0
  have k2 : (1 / 2 : ℝ) ^ ρ ≤ B * S := by
    refine le_trans ?_ k1
    exact le_mul_of_one_le_left (by positivity) hr1
  have k3 : ((r : ℝ) ^ (2 * k - 1))⁻¹ * pairAvg (d := d) (L := 2 * n) t
      (fun w w' => ((tdist (stk w n) (stk w' n) : ℝ) + 1) ^ (2 * k)) ≤ C₁ * S := by
    refine (mul_le_mul_of_nonneg_left m1 (by positivity)).trans (le_of_eq ?_)
    rw [hS]; field_simp
  have k4 : r * (C₂ * ((n : ℝ) + 1) ^ k / ((ρ : ℝ) + 1) ^ (2 * k)) ≤ 48 ^ (2 * k) * C₂ * S := by
    have h7 : (r : ℝ) ^ (2 * k) ≤ 48 ^ (2 * k) * ((ρ : ℝ) + 1) ^ (2 * k) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hr0.le hρ3 _
    have h8 : 1 / ((ρ : ℝ) + 1) ^ (2 * k) ≤ 48 ^ (2 * k) / (r : ℝ) ^ (2 * k) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact h7
    calc r * (C₂ * ((n : ℝ) + 1) ^ k / ((ρ : ℝ) + 1) ^ (2 * k))
        = r * (C₂ * ((n : ℝ) + 1) ^ k) * (1 / ((ρ : ℝ) + 1) ^ (2 * k)) := by ring
      _ ≤ r * (C₂ * ((n : ℝ) + 1) ^ k) * (48 ^ (2 * k) / (r : ℝ) ^ (2 * k)) :=
          mul_le_mul_of_nonneg_left h8 (by positivity)
      _ = _ := by rw [hS, er]; field_simp
  have k5 := mul_le_mul_of_nonneg_left m2 hr0.le
  have e2 : (8 * B + 14 * (3 * C₁ + 2 * B + 48 ^ (2 * k) * C₂)) * ((n : ℝ) + 1) ^ k / (r : ℝ) ^ (2 * k - 1) =
      8 * (B * S) + 14 * (3 * (C₁ * S) + (2 * (B * S) + 48 ^ (2 * k) * C₂ * S)) := by rw [hS]; ring
  rw [e2]
  rw [mul_add] at k5
  linarith

/-! ### The height function -/

/-- At time zero the height function is `|r|`. -/
lemma height_zero_time (η : Bond d) {q : Matrix (Fin d) (Fin d) ℂ} (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0)
    (r : ℤ) : height η q 0 r = |(r : ℝ)| := by
  have hχ := Kpz.CurrentBound.chi_pos hqH hq0
  have h : ∀ x : ℤ, |(r : ℝ) - x| * η.ct q 0 x = if x = 0 then |(r : ℝ)| else 0 := fun x => by
    unfold Bond.ct
    rw [η.U_zero, inner_qv_qv hqH hq]
    split_ifs with hx
    · rw [hx, Complex.ofReal_re, div_self hχ.ne', Int.cast_zero, sub_zero, mul_one]
    · simp
  unfold height
  rw [tsum_congr h, tsum_ite_eq]

omit [NeZero d] in
/-- At time zero both measurements agree. -/
lemma pairAvg_zero_time (f : Config d L → Config d L → ℝ) : pairAvg 0 f = avg fun w => f w w := by
  unfold pairAvg avg
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single w]
  · simp [tw]
  · intro w' _ h
    simp [tw, Matrix.one_apply_ne h.symm]
  · simp

omit [NeZero d] in
/-- The Lieb–Robinson error is exponentially small in the length. -/
lemma height_error_le_pow (hd : 3 ≤ d) {t : ℝ} {n : ℕ} (hn : profRate d * (1 + |t|) ≤ n) :
    64 / 3 * d * Real.exp (40 * d * |t|) * |t| / 4 ^ n ≤ 22 * (n : ℝ) ^ 2 * (1 / 2) ^ n := by
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have ht := abs_nonneg t
  unfold profRate at hn
  have hdn : (d : ℝ) ≤ n := by nlinarith
  have htn : |t| ≤ n := by nlinarith
  have h40 : 40 * d * |t| ≤ (n : ℝ) / 2 := by nlinarith
  have hE : Real.exp (40 * d * |t|) ≤ 2 ^ n := by
    refine (Real.exp_le_exp.2 h40).trans ?_
    have e : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [e]
    refine Real.exp_le_exp.2 ?_
    have := Real.log_two_gt_d9
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [div_le_iff₀ (by positivity), h4]
  calc 64 / 3 * d * Real.exp (40 * d * |t|) * |t| ≤ 64 / 3 * n * 2 ^ n * n := by gcongr
    _ ≤ 22 * (n : ℝ) ^ 2 * 2 ^ n := by
        have : 0 ≤ (n : ℝ) ^ 2 * 2 ^ n := by positivity
        nlinarith
    _ = 22 * (n : ℝ) ^ 2 * (1 / 2) ^ n * (2 ^ n * 2 ^ n) := by
        rw [one_div, inv_pow]; field_simp

/-- **Tail of the height function in an open chain** (lem:profile-tail (ii)). For every `k ≥ 1` there is a constant,
the same for all charges, such that for `n ≥ 80 d (1 + |t|)` and `1 ≤ |r| < n`

  `|h_t(r) - |r|| ≤ C (n+1)^k / |r|^{2k-1}`. -/
theorem exists_height_tail (hd : 3 ≤ d) (k : ℕ) (hk : 1 ≤ k) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {J X : Matrix (Fin d) (Fin d) ℂ}, IsCharge J X → ∀ (t : ℝ) {n r : ℕ}, profRate d * (1 + |t|) ≤ n → 1 ≤ r →
      r + 1 ≤ n → |height (sBond J) X t r - r| ≤ C * ((n : ℝ) + 1) ^ k / (r : ℝ) ^ (2 * k - 1) := by
  have hv3 := vel_ge_third hd
  have hv : 0 < vel d := by linarith
  obtain ⟨C₁, hC₁, h₁⟩ := exists_gl_change_le (d := d) hd k hk
  have hG := powGeom_nonneg (2 * k + 3)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * powGeom (2 * k + 3) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  refine ⟨C₁ + 22 * B * (22 * B + 6), by positivity, ?_⟩
  intro J X hX t n r hn hr hrn
  obtain ⟨W, q, hW1, hD, hq, hχq'⟩ := exists_charge_spectrum hX.unitary hX.herm hX.skew
  have hχq := hχq'.symm
  have hχ : 0 < susceptibility X := Kpz.CurrentBound.chi_pos hX.herm hX.ne_zero
  have hχq0 : 0 < chi q := by rw [← hχq]; exact hχ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hrn' : (r : ℝ) ≤ n := by exact_mod_cast (by omega : r ≤ n)
  have hj : ((n : ℤ) + (r : ℤ)).toNat = n + r := by omega
  have hrabs : ((r : ℤ)).natAbs + 1 ≤ n := by simpa using hrn
  have hvar : ∀ s : ℝ, pairAvg (d := d) (L := 2 * n) s
      (fun w w' => (altSum q (stk w' n) - altSum q (stk w ((n : ℤ) + (r : ℤ)).toNat)) ^ 2) =
      chi q * pairAvg (d := d) (L := 2 * n) s (fun w w' => Colour.gl d (tdist (stk w (n + r)) (stk w' n))) :=
    fun s => by rw [hj, pairAvg_cut_sq_eq (by omega) hq (by omega : n + r ≤ 2 * n) n s]
  have hh0 : ∀ s, 0 ≤ height (sBond J) X s r := fun s =>
    (height_bounds (sBond J) hX.conserves hX.herm hX.ne_zero hX.traceless s r).1
  have hP0 : ∀ s, 0 ≤ pairAvg (d := d) (L := 2 * n) s
      (fun w w' => Colour.gl d (tdist (stk w (n + r)) (stk w' n))) := fun s =>
    pairAvg_nonneg (by omega) s fun w w' => Colour.gl_nonneg (by omega) _
  have hs0 : 0 < √(chi q) := Real.sqrt_pos.2 hχq0
  -- the height function and the mean of `g`
  have hcmp : ∀ s : ℝ, |√(height (sBond J) X s r) - √(pairAvg (d := d) (L := 2 * n) s
      (fun w w' => Colour.gl d (tdist (stk w (n + r)) (stk w' n))))| ≤
        64 / 3 * d * Real.exp (40 * d * |s|) * |s| / 4 ^ n := fun s => by
    have h1 := abs_sqrt_height_sub_le hX.unitary hW1 hX.herm hX.ne_zero hX.skew hD s hrabs
    rw [hvar s, hχq, Real.sqrt_mul hχq0.le, Real.sqrt_mul hχq0.le, ← mul_sub, abs_mul, abs_of_pos hs0] at h1
    refine le_of_mul_le_mul_left (h1.trans (le_of_eq ?_)) hs0
    ring
  -- at time zero
  have hz : avg (fun w : Config d (2 * n) => Colour.gl d (tdist (stk w (n + r)) (stk w n))) = r := by
    have h1 := hcmp 0
    rw [abs_zero, mul_zero, zero_div] at h1
    have h2 := sub_eq_zero.1 (abs_nonpos_iff.1 h1)
    rw [Real.sqrt_inj (hh0 0) (hP0 0), height_zero_time _ hX.herm hX.ne_zero hX.traceless, pairAvg_zero_time] at h2
    rw [← h2, Int.cast_natCast, abs_of_nonneg hr0.le]
  have h2 := h₁ n r t hr (by omega)
  rw [hz] at h2
  -- the exponentially small error
  obtain ⟨P, hP⟩ : ∃ P, P = pairAvg (d := d) (L := 2 * n) t
      (fun w w' => Colour.gl d (tdist (stk w (n + r)) (stk w' n))) := ⟨_, rfl⟩
  have hP0' := hP0 t
  have hcmp' := hcmp t
  rw [← hP] at h2 hP0' hcmp'
  have hP9 : P ≤ 9 * n := by
    rw [hP, ← pairAvg_const (d := d) (L := 2 * n) (by omega) t (9 * n : ℝ)]
    refine pairAvg_mono t fun w w' => (Colour.gl_le hd _).trans ?_
    have e1 := length_stk_le w (n + r)
    have e2 := length_stk_le w' n
    have e3 : tdist (stk w (n + r)) (stk w' n) ≤ 3 * n := by unfold tdist; omega
    have e4 : (tdist (stk w (n + r)) (stk w' n) : ℝ) ≤ 3 * n := by exact_mod_cast e3
    rw [div_le_iff₀ hv]
    nlinarith
  have hsP : √P ≤ 3 * n := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have h3 := abs_sub_le_of_sqrt' (hh0 t) hP0' (hcmp'.trans (height_error_le_pow hd hn)) hsP
  have h4 : (n : ℝ) ^ (2 * k + 2) * (1 / 2) ^ n * n ≤ B := by
    rw [hB]
    refine le_trans ?_ (pow_mul_half_le (2 * k + 3) n)
    rw [mul_right_comm, ← pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
  have h5 : 22 * (n : ℝ) ^ 2 * (1 / 2) ^ n ≤ 22 * B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 (by norm_num))
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc (n : ℝ) ^ 2 * (1 / 2) ^ n ≤ (n : ℝ) ^ (2 * k + 2) * (1 / 2) ^ n :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn1 (by omega)) (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hn1
  have h6 : 22 * (n : ℝ) ^ 2 * (1 / 2) ^ n * (22 * (n : ℝ) ^ 2 * (1 / 2) ^ n + 2 * (3 * n)) ≤
      22 * B * (22 * B + 6) / (r : ℝ) ^ (2 * k - 1) := by
    have a1 : 22 * (n : ℝ) ^ 2 * (1 / 2) ^ n + 2 * (3 * n) ≤ (22 * B + 6) * n := by nlinarith
    have a2 : 22 * (n : ℝ) ^ 2 * (1 / 2) ^ n * n * (r : ℝ) ^ (2 * k - 1) ≤ 22 * B := by
      calc 22 * (n : ℝ) ^ 2 * (1 / 2) ^ n * n * (r : ℝ) ^ (2 * k - 1)
          ≤ 22 * (n : ℝ) ^ 2 * (1 / 2) ^ n * n * (n : ℝ) ^ (2 * k) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact (pow_le_pow_left₀ hr0.le hrn' _).trans (pow_le_pow_right₀ hn1 (by omega))
        _ = 22 * ((n : ℝ) ^ (2 * k + 2) * (1 / 2) ^ n * n) := by rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by norm_num)
    rw [le_div_iff₀ (by positivity)]
    calc 22 * (n : ℝ) ^ 2 * (1 / 2) ^ n * (22 * (n : ℝ) ^ 2 * (1 / 2) ^ n + 2 * (3 * n)) * (r : ℝ) ^ (2 * k - 1)
        ≤ 22 * (n : ℝ) ^ 2 * (1 / 2) ^ n * ((22 * B + 6) * n) * (r : ℝ) ^ (2 * k - 1) := by gcongr
      _ = 22 * (n : ℝ) ^ 2 * (1 / 2) ^ n * n * (r : ℝ) ^ (2 * k - 1) * (22 * B + 6) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right a2 (by positivity)
  have h7 : 22 * B * (22 * B + 6) / (r : ℝ) ^ (2 * k - 1) ≤
      22 * B * (22 * B + 6) * ((n : ℝ) + 1) ^ k / (r : ℝ) ^ (2 * k - 1) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
  have h8 := abs_sub_le (height (sBond J) X t r) P r
  have e : (C₁ + 22 * B * (22 * B + 6)) * ((n : ℝ) + 1) ^ k / (r : ℝ) ^ (2 * k - 1) =
      C₁ * ((n : ℝ) + 1) ^ k / (r : ℝ) ^ (2 * k - 1) +
        22 * B * (22 * B + 6) * ((n : ℝ) + 1) ^ k / (r : ℝ) ^ (2 * k - 1) := by ring
  rw [e]
  linarith

end Kpz.Singlet
