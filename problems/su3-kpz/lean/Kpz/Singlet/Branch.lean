import Kpz.Singlet.Words

/-! Colour statistics along a branch of the tree (lem:halves lem:colour-chain).

The colours read along a geodesic of the tree form, under the measures of this section, a
stationary chain: given the colour at one depth, the colour at the next depth is uniform among
the `d - 1` other colours. Here this is derived from symmetry alone, in an abstract form that is
used for the product measure on words (upper bound) and for the two-time measure of the
Temperley--Lieb dynamics (lower bound).

A `Branch` is a finite weighted set `Ω` with a reduced word `y ω` (the branch) and two families
of weight-preserving bijections: `loc s a b` fixes the branch up to depth `s + 1` and exchanges
the colours `a` and `b` of the letter at depth `s + 2` when the letter above is different from
both (a recolouring of the tree below one vertex), and `glob π` applies `π` to all letters of the
branch (a global recolouring). The consequences are the one-step relation `m1`, the uniform law of
a single letter `unif`, and two-sided bounds for the second moment of alternating sums of charges
along a segment of the branch (`seg_sq_le`, `seg_sq_ge`, `seg_sub_sq_ge`). -/

noncomputable section
open Finset

namespace Kpz.Singlet

variable {d : ℕ}

/-- The indicator of the colour `c`. -/
def ind (c : Fin d) : Fin d → ℝ := fun a => if a = c then 1 else 0

theorem lv_eq_sum_ind (f : Fin d → ℝ) (v : List (Fin d)) (i : ℕ) :
    lv f v i = ∑ c, f c * lv (ind c) v i := by
  unfold lv
  cases v[i]? with
  | none => simp
  | some x => simp [ind]

theorem sum_lv_ind (v : List (Fin d)) {i : ℕ} (h : i < v.length) : ∑ c, lv (ind c) v i = 1 := by
  simp [lv_of_lt h, ind]

theorem lv_mul_self (f : Fin d → ℝ) (v : List (Fin d)) (i : ℕ) :
    lv f v i * lv f v i = lv (fun a => f a ^ 2) v i := by
  unfold lv
  cases v[i]? with
  | none => simp
  | some x => simp [pow_two]

theorem lv_ne_zero {f : Fin d → ℝ} {v : List (Fin d)} {i : ℕ} (h : lv f v i ≠ 0) :
    i < v.length := by
  by_contra h'
  exact h (lv_of_le (by omega))

theorem lv_ind_map_swap (a b : Fin d) (v : List (Fin d)) (i : ℕ) :
    lv (ind b) (v.map (Equiv.swap a b)) i = lv (ind a) v i := by
  unfold lv
  rw [List.getElem?_map]
  cases v[i]? with
  | none => rfl
  | some x =>
    simp only [Option.map_some, Option.elim_some, ind, Equiv.swap_apply_eq_iff,
      Equiv.swap_apply_right]

theorem Reduced.lv_ind_mul {v : List (Fin d)} (hv : Reduced v) (c : Fin d) (i : ℕ) :
    lv (ind c) v i * lv (ind c) v (i + 1) = 0 := by
  by_cases h : i + 1 < v.length
  · rw [lv_of_lt h, lv_of_lt (by omega : i < v.length)]
    have := List.isChain_iff_getElem.1 hv i h
    unfold ind
    by_cases h1 : v[i] = c
    · by_cases h2 : v[i + 1] = c
      · exact absurd (h1.trans h2.symm) this
      · simp [h2]
    · simp [h1]
  · rw [lv_of_le (by omega : v.length ≤ i + 1), mul_zero]

/-- A weighted family of branches with its recolouring symmetries. -/
structure Branch (d : ℕ) (Ω : Type*) [Fintype Ω] where
  /-- the weight -/
  P : Ω → ℝ
  /-- the branch, a reduced word -/
  y : Ω → List (Fin d)
  /-- the depth above which the colours of the branch are free -/
  kk : Ω → ℕ
  /-- the depth up to which the colours of the branch are free -/
  ll : Ω → ℕ
  /-- recolouring below the vertex of depth `s + 1` of the branch -/
  loc : ℕ → Fin d → Fin d → Equiv.Perm Ω
  /-- global recolouring -/
  glob : Equiv.Perm (Fin d) → Equiv.Perm Ω
  P_nonneg : ∀ ω, 0 ≤ P ω
  reduced : ∀ ω, Reduced (y ω)
  ll_le : ∀ ω, ll ω ≤ (y ω).length
  loc_P : ∀ s a b ω, P (loc s a b ω) = P ω
  loc_kk : ∀ s a b ω, kk (loc s a b ω) = kk ω
  loc_ll : ∀ s a b ω, ll (loc s a b ω) = ll ω
  loc_take : ∀ s a b ω, (y (loc s a b ω)).take (s + 1) = (y ω).take (s + 1)
  loc_get : ∀ s a b ω, kk ω ≤ s → s + 1 < ll ω → (y ω)[s]? ≠ some a → (y ω)[s]? ≠ some b →
    (y (loc s a b ω))[s + 1]? = ((y ω)[s + 1]?).map (Equiv.swap a b)
  glob_P : ∀ π ω, P (glob π ω) = P ω
  glob_kk : ∀ π ω, kk (glob π ω) = kk ω
  glob_ll : ∀ π ω, ll (glob π ω) = ll ω
  glob_y : ∀ π ω, y (glob π ω) = (y ω).map π

namespace Branch

variable {Ω : Type*} [Fintype Ω] (B : Branch d Ω)

/-- A function invariant under the recolourings below the vertices of the branch. -/
def Rich {α : Type*} (T : Ω → α) : Prop := ∀ s a b ω, T (B.loc s a b ω) = T ω

/-- A function invariant under all recolourings. -/
def Coarse {α : Type*} (T : Ω → α) : Prop := B.Rich T ∧ ∀ π ω, T (B.glob π ω) = T ω

theorem lv_loc (f : Fin d → ℝ) {s j : ℕ} (h : s ≤ j) (a b : Fin d) (ω : Ω) :
    lv f (B.y (B.loc j a b ω)) s = lv f (B.y ω) s :=
  lv_eq_of_take_eq (B.loc_take j a b ω) (by omega)

/-- The weight of the colour `c` at depth `s` followed by the colour `a` at depth `s + 1`. -/
def pairW (s : ℕ) (T : Ω → ℝ) (a c : Fin d) : ℝ :=
  ∑ ω, B.P ω * T ω * (lv (ind c) (B.y ω) s * lv (ind a) (B.y ω) (s + 1))

/-- The recolouring below the vertex at depth `s + 1` exchanges the colours `a, b ≠ c` at depth
`s + 1` after the colour `c` at depth `s`. -/
theorem pairW_symm {s : ℕ} {T : Ω → ℝ} (hT : ∀ a b ω, T (B.loc s a b ω) = T ω)
    (hsupp : ∀ ω, T ω ≠ 0 → B.kk ω ≤ s ∧ s + 1 < B.ll ω) {a b c : Fin d} (hac : a ≠ c)
    (hbc : b ≠ c) : B.pairW s T a c = B.pairW s T b c := by
  unfold pairW
  rw [← Equiv.sum_comp (B.loc s a b)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [B.loc_P, hT, B.lv_loc _ le_rfl]
  by_cases hT0 : T ω = 0
  · simp [hT0]
  obtain ⟨h1, h2⟩ := hsupp ω hT0
  by_cases hc : (B.y ω)[s]? = some c
  · have h3 := B.loc_get s a b ω h1 h2 (by rw [hc]; simpa using fun h => hac h.symm)
      (by rw [hc]; simpa using fun h => hbc h.symm)
    congr 2
    unfold lv
    rw [h3]
    cases (B.y ω)[s + 1]? with
    | none => rfl
    | some x =>
      simp only [Option.map_some, Option.elim_some, ind, Equiv.swap_apply_eq_iff,
        Equiv.swap_apply_left]
  · have : lv (ind c) (B.y ω) s = 0 := by
      unfold lv
      cases h : (B.y ω)[s]? with
      | none => rfl
      | some x =>
        rw [h] at hc
        simp only [Option.elim_some, ind]
        rw [ite_eq_right]
        intro hx; exact hc (by rw [hx])
    rw [this]; ring

/-- A reduced word never repeats a colour at consecutive depths. -/
theorem pairW_self (s : ℕ) (T : Ω → ℝ) (c : Fin d) : B.pairW s T c c = 0 :=
  Finset.sum_eq_zero fun ω _ => by rw [(B.reduced ω).lv_ind_mul, mul_zero]

/-- Given the colour `c` at depth `s`, each of the `d - 1` other colours has the same weight at
depth `s + 1`. -/
theorem pairW_eq {s : ℕ} {T : Ω → ℝ} (hT : ∀ a b ω, T (B.loc s a b ω) = T ω)
    (hsupp : ∀ ω, T ω ≠ 0 → B.kk ω ≤ s ∧ s + 1 < B.ll ω) {a c : Fin d} (hac : a ≠ c) :
    ((d : ℝ) - 1) * B.pairW s T a c = ∑ b, B.pairW s T b c := by
  classical
  rw [← Finset.sum_erase (f := fun b => B.pairW s T b c) Finset.univ (B.pairW_self s T c),
    Finset.sum_congr rfl fun b hb => B.pairW_symm hT hsupp (Finset.ne_of_mem_erase hb) hac,
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hd : 1 ≤ d := Fin.pos c
  rw [Nat.cast_sub hd, Nat.cast_one]

/-- One step of the colour chain: given the branch up to depth `s + 1`, the letter at depth
`s + 2` is uniform among the colours different from the letter at depth `s + 1`. -/
theorem m1 {q : Fin d → ℝ} (hq : ∑ a, q a = 0) (s : ℕ) {T : Ω → ℝ}
    (hT : ∀ a b ω, T (B.loc s a b ω) = T ω)
    (hsupp : ∀ ω, T ω ≠ 0 → B.kk ω ≤ s ∧ s + 1 < B.ll ω) :
    ((d : ℝ) - 1) * ∑ ω, B.P ω * T ω * lv q (B.y ω) (s + 1) =
      -∑ ω, B.P ω * T ω * lv q (B.y ω) s := by
  classical
  set m : Fin d → Fin d → ℝ := B.pairW s T with hm
  have hself : ∀ c, m c c = 0 := B.pairW_self s T
  have hM : ∀ a c, a ≠ c → ((d : ℝ) - 1) * m a c = ∑ b, m b c :=
    fun a c hac => B.pairW_eq hT hsupp hac
  have hL : ∑ ω, B.P ω * T ω * lv q (B.y ω) (s + 1) = ∑ c, ∑ a, q a * m a c := by
    have e1 : ∀ c, ∑ a, q a * m a c = ∑ ω, ∑ a,
        q a * (B.P ω * T ω * (lv (ind c) (B.y ω) s * lv (ind a) (B.y ω) (s + 1))) := fun c => by
      simp only [hm, pairW, Finset.mul_sum]; exact Finset.sum_comm
    rw [Finset.sum_congr rfl fun c _ => e1 c, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [lv_eq_sum_ind q (B.y ω) (s + 1), Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h0 : lv (ind a) (B.y ω) (s + 1) = 0
    · simp [h0]
    · have h1 : s < (B.y ω).length := by have := lv_ne_zero h0; omega
      rw [← Finset.sum_congr rfl fun c _ => by
        rw [show q a * (B.P ω * T ω * (lv (ind c) (B.y ω) s * lv (ind a) (B.y ω) (s + 1))) =
          lv (ind c) (B.y ω) s * (B.P ω * T ω * (q a * lv (ind a) (B.y ω) (s + 1))) by ring],
        ← Finset.sum_mul, sum_lv_ind _ h1, one_mul]
  have hR : ∑ ω, B.P ω * T ω * lv q (B.y ω) s = ∑ c, q c * ∑ a, m a c := by
    have e2 : ∀ c, q c * ∑ a, m a c = ∑ ω, ∑ a,
        q c * (B.P ω * T ω * (lv (ind c) (B.y ω) s * lv (ind a) (B.y ω) (s + 1))) := fun c => by
      simp only [hm, pairW, Finset.mul_sum]; exact Finset.sum_comm
    rw [Finset.sum_congr rfl fun c _ => e2 c, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hT0 : T ω = 0
    · simp [hT0]
    have h1 : s + 1 < (B.y ω).length := lt_of_lt_of_le (hsupp ω hT0).2 (B.ll_le ω)
    rw [lv_eq_sum_ind q (B.y ω) s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_congr rfl fun a _ => by
      rw [show q c * (B.P ω * T ω * (lv (ind c) (B.y ω) s * lv (ind a) (B.y ω) (s + 1))) =
        lv (ind a) (B.y ω) (s + 1) * (B.P ω * T ω * (q c * lv (ind c) (B.y ω) s)) by ring],
      ← Finset.sum_mul, sum_lv_ind _ h1, one_mul]
  rw [hL, hR, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  have h2 : ∀ a, ((d : ℝ) - 1) * (q a * m a c) =
      (q a - if a = c then q c else 0) * ∑ b, m b c := by
    intro a
    by_cases hac : a = c
    · subst hac; rw [hself]; simp
    · rw [ite_eq_right hac, sub_zero, ← hM a c hac]; ring
  rw [Finset.sum_congr rfl fun a _ => h2 a, ← Finset.sum_mul, Finset.sum_sub_distrib, hq,
    Finset.sum_ite_eq' Finset.univ c (fun _ => q c)]
  simp

/-- The inverse of the number of free colours at a vertex different from the root. -/
def rr (d : ℕ) : ℝ := ((d : ℝ) - 1)⁻¹

theorem rr_nonneg (hd : 2 ≤ d) : 0 ≤ rr d := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact inv_nonneg.2 (by linarith)

theorem rr_le_half (hd : 3 ≤ d) : rr d ≤ 1 / 2 := by
  have : (3 : ℝ) ≤ d := by exact_mod_cast hd
  unfold rr
  rw [one_div]
  exact inv_anti₀ (by norm_num) (by linarith)

/-- The susceptibility of the charge with eigenvalues `q`. -/
def chi (q : Fin d → ℝ) : ℝ := (∑ a, q a ^ 2) / d

theorem chi_nonneg (q : Fin d → ℝ) : 0 ≤ chi q :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg d)

theorem m1' (hd : 2 ≤ d) {q : Fin d → ℝ} (hq : ∑ a, q a = 0) (s : ℕ) {T : Ω → ℝ}
    (hT : ∀ a b ω, T (B.loc s a b ω) = T ω)
    (hsupp : ∀ ω, T ω ≠ 0 → B.kk ω ≤ s ∧ s + 1 < B.ll ω) :
    ∑ ω, B.P ω * T ω * lv q (B.y ω) (s + 1) = -rr d * ∑ ω, B.P ω * T ω * lv q (B.y ω) s := by
  have h := B.m1 hq s hT hsupp
  have hd' : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  unfold rr
  rw [neg_mul, ← mul_neg, ← h, inv_mul_cancel_left₀ hd']

/-- The colour chain along the branch: correlations decay by the factor `-1/(d-1)` per step. -/
theorem chain (hd : 2 ≤ d) {q : Fin d → ℝ} (hq : ∑ a, q a = 0) {s : ℕ} {T : Ω → ℝ}
    (hT : ∀ j, s ≤ j → ∀ a b ω, T (B.loc j a b ω) = T ω) (n : ℕ)
    (hsupp : ∀ ω, T ω ≠ 0 → B.kk ω ≤ s ∧ s + n < B.ll ω) :
    ∑ ω, B.P ω * T ω * lv q (B.y ω) (s + n) =
      (-rr d) ^ n * ∑ ω, B.P ω * T ω * lv q (B.y ω) s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, B.m1' hd hq (s + n) (hT (s + n) (by omega))
      (fun ω h => ⟨by have := (hsupp ω h).1; omega, by have := (hsupp ω h).2; omega⟩),
      ih (fun ω h => ⟨(hsupp ω h).1, by have := (hsupp ω h).2; omega⟩), pow_succ]
    ring

/-- A letter of the branch is uniformly distributed given the coarse data. -/
theorem unif (f : Fin d → ℝ) (s : ℕ) {T : Ω → ℝ} (hT : ∀ π ω, T (B.glob π ω) = T ω)
    (hsupp : ∀ ω, T ω ≠ 0 → s < B.ll ω) :
    (d : ℝ) * ∑ ω, B.P ω * T ω * lv f (B.y ω) s = (∑ a, f a) * ∑ ω, B.P ω * T ω := by
  classical
  set n : Fin d → ℝ := fun a => ∑ ω, B.P ω * T ω * lv (ind a) (B.y ω) s with hn
  have hsymm : ∀ a b, n a = n b := by
    intro a b
    simp only [hn]
    rw [← Equiv.sum_comp (B.glob (Equiv.swap b a))]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [B.glob_P, hT, B.glob_y, lv_ind_map_swap]
  have hsum : ∑ a, n a = ∑ ω, B.P ω * T ω := by
    simp only [hn]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hT0 : T ω = 0
    · simp [hT0]
    rw [← Finset.mul_sum, sum_lv_ind _ (lt_of_lt_of_le (hsupp ω hT0) (B.ll_le ω)), mul_one]
  have hf : ∑ ω, B.P ω * T ω * lv f (B.y ω) s = ∑ a, f a * n a := by
    simp only [hn, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [lv_eq_sum_ind f (B.y ω) s, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hdn : ∀ a, (d : ℝ) * n a = ∑ b, n b := by
    intro a
    rw [Finset.sum_congr rfl fun b _ => hsymm b a, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hf, Finset.mul_sum, ← hsum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by rw [← hdn a]; ring

/-- The covariance of the charges of two letters of the branch. -/
theorem cov (hd : 2 ≤ d) {q : Fin d → ℝ} (hq : ∑ a, q a = 0) (s n : ℕ) {T : Ω → ℝ}
    (hT : B.Coarse T) (hsupp : ∀ ω, T ω ≠ 0 → B.kk ω ≤ s ∧ s + n < B.ll ω) :
    ∑ ω, B.P ω * T ω * (lv q (B.y ω) s * lv q (B.y ω) (s + n)) =
      (-rr d) ^ n * (chi q * ∑ ω, B.P ω * T ω) := by
  have h1 := B.chain hd hq (s := s) (T := fun ω => T ω * lv q (B.y ω) s)
    (fun j hj a b ω => by
      show T (B.loc j a b ω) * lv q (B.y (B.loc j a b ω)) s = T ω * lv q (B.y ω) s
      rw [hT.1 j a b ω, B.lv_loc _ hj]) n
    (fun ω h => hsupp ω (left_ne_zero_of_mul h))
  have h2 := B.unif (fun a => q a ^ 2) s hT.2 (fun ω h => by have := hsupp ω h; omega)
  have hd0 : (d : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  calc ∑ ω, B.P ω * T ω * (lv q (B.y ω) s * lv q (B.y ω) (s + n))
      = ∑ ω, B.P ω * (T ω * lv q (B.y ω) s) * lv q (B.y ω) (s + n) :=
        Finset.sum_congr rfl fun ω _ => by ring
    _ = (-rr d) ^ n * ∑ ω, B.P ω * (T ω * lv q (B.y ω) s) * lv q (B.y ω) s := h1
    _ = (-rr d) ^ n * ∑ ω, B.P ω * T ω * lv (fun a => q a ^ 2) (B.y ω) s := by
        congr 1
        exact Finset.sum_congr rfl fun ω _ => by rw [← lv_mul_self]; ring
    _ = (-rr d) ^ n * (chi q * ∑ ω, B.P ω * T ω) := by
        congr 1
        unfold chi
        rw [div_mul_eq_mul_div, ← h2, mul_div_cancel_left₀ _ hd0]

/-! ### Second moments of alternating sums along a segment -/

section Segment

variable (I₀ I₁ : Ω → ℕ)

/-- The indicator that the depth `s` belongs to the segment `I₀ ≤ s < I₁`. -/
def inI (s : ℕ) (ω : Ω) : ℝ := if I₀ ω ≤ s ∧ s < I₁ ω then 1 else 0

omit [Fintype Ω] in
theorem inI_ne_zero {I₀ I₁ : Ω → ℕ} {s : ℕ} {ω : Ω} (h : inI I₀ I₁ s ω ≠ 0) :
    I₀ ω ≤ s ∧ s < I₁ ω := by
  unfold inI at h
  by_contra h'
  exact h (ite_eq_right h')

omit [Fintype Ω] in
theorem inI_nonneg (s : ℕ) (ω : Ω) : 0 ≤ inI I₀ I₁ s ω := by
  unfold inI; split_ifs <;> norm_num

omit [Fintype Ω] in
theorem inI_le_one (s : ℕ) (ω : Ω) : inI I₀ I₁ s ω ≤ 1 := by
  unfold inI; split_ifs <;> norm_num

omit [Fintype Ω] in
theorem inI_mul_self (s : ℕ) (ω : Ω) : inI I₀ I₁ s ω * inI I₀ I₁ s ω = inI I₀ I₁ s ω := by
  unfold inI; split_ifs <;> norm_num

variable {I₀ I₁}

theorem coarse_inI (h₀ : B.Coarse I₀) (h₁ : B.Coarse I₁) (s : ℕ) : B.Coarse (inI I₀ I₁ s) :=
  ⟨fun j a b ω => by unfold inI; rw [h₀.1 j a b ω, h₁.1 j a b ω],
    fun π ω => by unfold inI; rw [h₀.2 π ω, h₁.2 π ω]⟩

theorem Coarse.mul {T T' : Ω → ℝ} (h : B.Coarse T) (h' : B.Coarse T') :
    B.Coarse fun ω => T ω * T' ω :=
  ⟨fun j a b ω => by
      show T (B.loc j a b ω) * T' (B.loc j a b ω) = T ω * T' ω
      rw [h.1 j a b ω, h'.1 j a b ω],
    fun π ω => by
      show T (B.glob π ω) * T' (B.glob π ω) = T ω * T' ω
      rw [h.2 π ω, h'.2 π ω]⟩

variable (I₀ I₁)

/-- The alternating sum of the charges of the letters of the branch at the depths `s` with
`I₀ ≤ s < I₁` (as a sum over `s < K`). -/
def seg (K : ℕ) (q : Fin d → ℝ) (ω : Ω) : ℝ :=
  ∑ s ∈ range K, inI I₀ I₁ s ω * ((-1 : ℝ) ^ s * lv q (B.y ω) s)

/-- The number of depths `s < K` in the segment. -/
def len (K : ℕ) (ω : Ω) : ℝ := ∑ s ∈ range K, inI I₀ I₁ s ω

theorem seg_eq_Ico {K : ℕ} (q : Fin d → ℝ) {ω : Ω} (h : I₁ ω ≤ K) :
    B.seg I₀ I₁ K q ω = ∑ s ∈ Ico (I₀ ω) (I₁ ω), (-1 : ℝ) ^ s * lv q (B.y ω) s := by
  unfold seg inI
  simp only [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  congr 1
  ext s
  simp only [mem_filter, mem_range, mem_Ico]
  omega

omit [Fintype Ω] in
theorem len_eq {K : ℕ} {ω : Ω} (h : I₁ ω ≤ K) :
    len I₀ I₁ K ω = ((I₁ ω - I₀ ω : ℕ) : ℝ) := by
  unfold len inI
  rw [Finset.sum_boole]
  have : (range K).filter (fun s => I₀ ω ≤ s ∧ s < I₁ ω) = Ico (I₀ ω) (I₁ ω) := by
    ext s
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [this, Nat.card_Ico]

/-- The weight of the event that two depths belong to the segment. -/
def w2 (s s' : ℕ) : ℝ := ∑ ω, B.P ω * (inI I₀ I₁ s ω * inI I₀ I₁ s' ω)

theorem w2_comm (s s' : ℕ) : B.w2 I₀ I₁ s s' = B.w2 I₀ I₁ s' s :=
  Finset.sum_congr rfl fun ω _ => by ring

theorem w2_nonneg (s s' : ℕ) : 0 ≤ B.w2 I₀ I₁ s s' :=
  Finset.sum_nonneg fun ω _ =>
    mul_nonneg (B.P_nonneg ω) (mul_nonneg (inI_nonneg _ _ _ _) (inI_nonneg _ _ _ _))

variable {I₀ I₁}

theorem pair_aux (hd : 2 ≤ d) {q : Fin d → ℝ} (hq : ∑ a, q a = 0) (h₀ : B.Coarse I₀)
    (h₁ : B.Coarse I₁) (hk : ∀ ω, B.kk ω ≤ I₀ ω) (hl : ∀ ω, I₁ ω ≤ B.ll ω) (s n : ℕ) :
    ∑ ω, B.P ω * ((inI I₀ I₁ s ω * ((-1 : ℝ) ^ s * lv q (B.y ω) s)) *
        (inI I₀ I₁ (s + n) ω * ((-1 : ℝ) ^ (s + n) * lv q (B.y ω) (s + n)))) =
      chi q * (rr d ^ n * B.w2 I₀ I₁ s (s + n)) := by
  have hc := B.cov hd hq s n (T := fun ω => inI I₀ I₁ s ω * inI I₀ I₁ (s + n) ω)
    ((B.coarse_inI h₀ h₁ s).mul B (B.coarse_inI h₀ h₁ (s + n)))
    (fun ω h => by
      have h1 := inI_ne_zero (left_ne_zero_of_mul h)
      have h2 := inI_ne_zero (right_ne_zero_of_mul h)
      have := hk ω; have := hl ω
      exact ⟨by omega, by omega⟩)
  have e1 : (-1 : ℝ) ^ s * (-1) ^ (s + n) = (-1) ^ n := by
    rw [pow_add, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp
  have e2 : (-1 : ℝ) ^ n * (-rr d) ^ n = rr d ^ n := by
    rw [← mul_pow]; simp
  calc _ = (-1 : ℝ) ^ n * ∑ ω, B.P ω * (inI I₀ I₁ s ω * inI I₀ I₁ (s + n) ω) *
          (lv q (B.y ω) s * lv q (B.y ω) (s + n)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [← e1]; ring
    _ = (-1 : ℝ) ^ n * ((-rr d) ^ n * (chi q * B.w2 I₀ I₁ s (s + n))) := by rw [hc]; rfl
    _ = _ := by rw [← mul_assoc, e2]; ring

/-- The second moment of the alternating sum along a segment of the branch whose ends are
functions of the coarse data. -/
theorem second_moment (hd : 2 ≤ d) {q : Fin d → ℝ} (hq : ∑ a, q a = 0) (h₀ : B.Coarse I₀)
    (h₁ : B.Coarse I₁) (hk : ∀ ω, B.kk ω ≤ I₀ ω) (hl : ∀ ω, I₁ ω ≤ B.ll ω) (K : ℕ) :
    ∑ ω, B.P ω * B.seg I₀ I₁ K q ω ^ 2 =
      chi q * ∑ s ∈ range K, ∑ s' ∈ range K, rr d ^ (s - s' + (s' - s)) * B.w2 I₀ I₁ s s' := by
  have h1 : ∀ ω, B.P ω * B.seg I₀ I₁ K q ω ^ 2 = ∑ s ∈ range K, ∑ s' ∈ range K,
      B.P ω * ((inI I₀ I₁ s ω * ((-1 : ℝ) ^ s * lv q (B.y ω) s)) *
        (inI I₀ I₁ s' ω * ((-1 : ℝ) ^ s' * lv q (B.y ω) s'))) := by
    intro ω
    rw [seg, pow_two, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => Finset.mul_sum _ _ _
  rw [Finset.sum_congr rfl fun ω _ => h1 ω, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rcases le_total s s' with h | h
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [B.pair_aux hd hq h₀ h₁ hk hl, show s - (s + n) + (s + n - s) = n by omega]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show s' + n - s' + (s' - (s' + n)) = n by omega, w2_comm,
      ← B.pair_aux hd hq h₀ h₁ hk hl s' n]
    exact Finset.sum_congr rfl fun ω _ => by ring

theorem geom_le_two {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) (n : ℕ) :
    ∑ i ∈ range n, x ^ i ≤ 2 := by
  have h := mul_neg_geom_sum x n
  have hp : 0 ≤ x ^ n := pow_nonneg h0 n
  have hs : 0 ≤ ∑ i ∈ range n, x ^ i := Finset.sum_nonneg fun i _ => pow_nonneg h0 i
  nlinarith

theorem sum_dist_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) (s K : ℕ) :
    ∑ s' ∈ range K, x ^ (s - s' + (s' - s)) ≤ 3 := by
  have hsub : range K ⊆ range s ∪ Ico s K := by
    intro i hi
    simp only [mem_union, mem_range, mem_Ico] at *
    omega
  have hdisj : Disjoint (range s) (Ico s K) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [mem_range, mem_Ico] at *
    omega
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => pow_nonneg h0 _).trans ?_
  rw [Finset.sum_union hdisj]
  have e1 : ∑ i ∈ range s, x ^ (s - i + (i - s)) = x * ∑ j ∈ range s, x ^ j := by
    rw [← Finset.sum_range_reflect, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [← pow_succ', show s - (s - 1 - i) + (s - 1 - i - s) = i + 1 by omega]
  have e2 : ∑ i ∈ Ico s K, x ^ (s - i + (i - s)) = ∑ j ∈ range (K - s), x ^ j := by
    rw [Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by rw [show s - (s + i) + (s + i - s) = i by omega]
  rw [e1, e2]
  have := geom_le_two h0 h1 s
  have := geom_le_two h0 h1 (K - s)
  have hs : 0 ≤ ∑ i ∈ range s, x ^ i := Finset.sum_nonneg fun i _ => pow_nonneg h0 i
  nlinarith

/-- Upper bound for the second moment of the alternating sum along a segment. -/
theorem seg_sq_le (hd : 3 ≤ d) {q : Fin d → ℝ} (hq : ∑ a, q a = 0) (h₀ : B.Coarse I₀)
    (h₁ : B.Coarse I₁) (hk : ∀ ω, B.kk ω ≤ I₀ ω) (hl : ∀ ω, I₁ ω ≤ B.ll ω) (K : ℕ) :
    ∑ ω, B.P ω * B.seg I₀ I₁ K q ω ^ 2 ≤ 3 * chi q * ∑ ω, B.P ω * len I₀ I₁ K ω := by
  rw [B.second_moment (by omega) hq h₀ h₁ hk hl, mul_comm 3, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (chi_nonneg q)
  have hr0 := rr_nonneg (show 2 ≤ d by omega)
  have hw : ∀ s s', B.w2 I₀ I₁ s s' ≤ ∑ ω, B.P ω * inI I₀ I₁ s ω := fun s s' =>
    Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (inI_nonneg _ _ _ _) (inI_le_one _ _ _ _)) (B.P_nonneg ω)
  calc ∑ s ∈ range K, ∑ s' ∈ range K, rr d ^ (s - s' + (s' - s)) * B.w2 I₀ I₁ s s'
      ≤ ∑ s ∈ range K, ∑ s' ∈ range K,
          rr d ^ (s - s' + (s' - s)) * ∑ ω, B.P ω * inI I₀ I₁ s ω :=
        Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun s' _ =>
          mul_le_mul_of_nonneg_left (hw s s') (pow_nonneg hr0 _)
    _ ≤ ∑ s ∈ range K, 3 * ∑ ω, B.P ω * inI I₀ I₁ s ω := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_dist_le hr0 (rr_le_half hd) s K)
          (Finset.sum_nonneg fun ω _ => mul_nonneg (B.P_nonneg ω) (inI_nonneg _ _ _ _))
    _ = 3 * ∑ ω, B.P ω * len I₀ I₁ K ω := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun ω _ => by rw [len, Finset.mul_sum]

/-- Lower bound for the second moment of the alternating sum along a segment. -/
theorem seg_sq_ge (hd : 2 ≤ d) {q : Fin d → ℝ} (hq : ∑ a, q a = 0) (h₀ : B.Coarse I₀)
    (h₁ : B.Coarse I₁) (hk : ∀ ω, B.kk ω ≤ I₀ ω) (hl : ∀ ω, I₁ ω ≤ B.ll ω) (K : ℕ) :
    chi q * ∑ ω, B.P ω * len I₀ I₁ K ω ≤ ∑ ω, B.P ω * B.seg I₀ I₁ K q ω ^ 2 := by
  rw [B.second_moment hd hq h₀ h₁ hk hl]
  refine mul_le_mul_of_nonneg_left ?_ (chi_nonneg q)
  have hr0 := rr_nonneg hd
  calc ∑ ω, B.P ω * len I₀ I₁ K ω = ∑ s ∈ range K, B.w2 I₀ I₁ s s := by
        unfold w2
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [len, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by rw [inI_mul_self]
    _ ≤ ∑ s ∈ range K, ∑ s' ∈ range K, rr d ^ (s - s' + (s' - s)) * B.w2 I₀ I₁ s s' := by
        refine Finset.sum_le_sum fun s hs => ?_
        have := Finset.single_le_sum (f := fun s' => rr d ^ (s - s' + (s' - s)) * B.w2 I₀ I₁ s s')
          (fun s' _ => mul_nonneg (pow_nonneg hr0 _) (B.w2_nonneg I₀ I₁ s s')) hs
        simpa using this

end Segment

/-! ### The segment between the two depths `kk`, `ll`, with a subtracted term -/

section Lower

theorem coarse_kk : B.Coarse B.kk := ⟨B.loc_kk, B.glob_kk⟩

theorem coarse_ll : B.Coarse B.ll := ⟨B.loc_ll, B.glob_ll⟩

/-- The indicator of the event `kk = κ`. -/
def ev (κ : ℕ) (ω : Ω) : ℝ := if B.kk ω = κ then 1 else 0

theorem coarse_ev (κ : ℕ) : B.Coarse (B.ev κ) :=
  ⟨fun j a b ω => by unfold ev; rw [B.loc_kk], fun π ω => by unfold ev; rw [B.glob_kk]⟩

theorem sum_ev {K : ℕ} {ω : Ω} (h : B.kk ω ≤ K) : ∑ κ ∈ range (K + 1), B.ev κ ω = 1 := by
  unfold ev
  rw [Finset.sum_ite_eq (range (K + 1)) (B.kk ω) (fun _ => (1 : ℝ)), ite_eq_left]
  exact Finset.mem_range.2 (by omega)

/-- The geometric weight of the depths `κ ≤ s < ll`. -/
def geo (κ K : ℕ) (ω : Ω) : ℝ :=
  ∑ s ∈ range K, if κ ≤ s ∧ s < B.ll ω then rr d ^ (s - κ) else 0

theorem geo_nonneg (hd : 2 ≤ d) (κ K : ℕ) (ω : Ω) : 0 ≤ B.geo κ K ω :=
  Finset.sum_nonneg fun s _ => by
    split_ifs
    · exact pow_nonneg (rr_nonneg hd) _
    · exact le_rfl

theorem geo_le (hd : 3 ≤ d) (κ K : ℕ) (ω : Ω) : B.geo κ K ω ≤ 3 := by
  have hr0 := rr_nonneg (show 2 ≤ d by omega)
  refine le_trans (Finset.sum_le_sum fun s _ => ?_) (sum_dist_le hr0 (rr_le_half hd) κ K)
  split_ifs with h
  · rw [show κ - s + (s - κ) = s - κ by omega]
  · exact pow_nonneg hr0 _

theorem geo_glob (κ K : ℕ) (π : Equiv.Perm (Fin d)) (ω : Ω) :
    B.geo κ K (B.glob π ω) = B.geo κ K ω := by
  unfold geo; rw [B.glob_ll]

theorem geo_ne_zero {κ K : ℕ} {ω : Ω} (h : B.geo κ K ω ≠ 0) : κ < B.ll ω := by
  by_contra h'
  apply h
  unfold geo
  exact Finset.sum_eq_zero fun s _ => ite_eq_right (by omega)

theorem low_fixed (hd : 3 ≤ d) {q : Fin d → ℝ} (hq : ∑ a, q a = 0)
    (hkl : ∀ ω, B.kk ω ≤ B.ll ω) (K : ℕ) {A₀ : Ω → ℝ} (hA : B.Rich A₀) (κ : ℕ) :
    chi q * (∑ ω, B.P ω * (B.ev κ ω * len B.kk B.ll K ω) - 9 * ∑ ω, B.P ω * B.ev κ ω) ≤
      ∑ ω, B.P ω * (B.ev κ ω * (B.seg B.kk B.ll K q ω - A₀ ω) ^ 2) := by
  classical
  have hd2 : 2 ≤ d := by omega
  have hd0 : (d : ℝ) ≠ 0 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set E := B.ev κ with hE
  have hEc : B.Coarse E := B.coarse_ev κ
  have hE0 : ∀ ω, 0 ≤ E ω := fun ω => by simp only [hE, ev]; split_ifs <;> norm_num
  have hEE : ∀ ω, E ω * E ω = E ω := fun ω => by simp only [hE, ev]; split_ifs <;> norm_num
  -- the cross term
  have hcross : ∑ ω, B.P ω * (E ω * A₀ ω) * B.seg B.kk B.ll K q ω =
      ∑ ω, B.P ω * (E ω * A₀ ω) * ((-1 : ℝ) ^ κ * lv q (B.y ω) κ * B.geo κ K ω) := by
    have hs : ∀ s, ∑ ω, B.P ω * (E ω * A₀ ω) *
          (inI B.kk B.ll s ω * ((-1 : ℝ) ^ s * lv q (B.y ω) s)) =
        ∑ ω, B.P ω * (E ω * A₀ ω) * ((-1 : ℝ) ^ κ * lv q (B.y ω) κ *
          (if κ ≤ s ∧ s < B.ll ω then rr d ^ (s - κ) else 0)) := by
      intro s
      rcases Nat.lt_or_ge s κ with h | h
      · refine Finset.sum_congr rfl fun ω _ => ?_
        have h1 : E ω * inI B.kk B.ll s ω = 0 := by
          simp only [hE, ev, inI]
          by_cases hk : B.kk ω = κ
          · rw [ite_eq_right (show ¬ (B.kk ω ≤ s ∧ s < B.ll ω) by omega), mul_zero]
          · rw [ite_eq_right hk, zero_mul]
        rw [ite_eq_right (show ¬ (κ ≤ s ∧ s < B.ll ω) by omega), mul_zero, mul_zero]
        linear_combination (B.P ω * A₀ ω * ((-1 : ℝ) ^ s * lv q (B.y ω) s)) * h1
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
        have hch := B.chain hd2 hq (s := κ)
          (T := fun ω => E ω * A₀ ω * inI B.kk B.ll (κ + n) ω)
          (fun j _ a b ω => by
            show E (B.loc j a b ω) * A₀ (B.loc j a b ω) * inI B.kk B.ll (κ + n) (B.loc j a b ω) =
              E ω * A₀ ω * inI B.kk B.ll (κ + n) ω
            rw [hEc.1 j a b ω, hA j a b ω,
              (B.coarse_inI B.coarse_kk B.coarse_ll (κ + n)).1 j a b ω]) n
          (fun ω h => by
            have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul h)
            have h2 := inI_ne_zero (right_ne_zero_of_mul h)
            have h3 : B.kk ω = κ := by
              by_contra h'
              exact h1 (by simp only [hE, ev]; exact ite_eq_right h')
            exact ⟨by omega, h2.2⟩)
        have e2 : (-1 : ℝ) ^ (κ + n) * (-rr d) ^ n = (-1) ^ κ * rr d ^ n := by
          rw [pow_add, mul_assoc, ← mul_pow]; simp
        calc _ = (-1 : ℝ) ^ (κ + n) * ∑ ω, B.P ω * (E ω * A₀ ω * inI B.kk B.ll (κ + n) ω) *
              lv q (B.y ω) (κ + n) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ => by ring
          _ = (-1 : ℝ) ^ κ * rr d ^ n * ∑ ω, B.P ω * (E ω * A₀ ω * inI B.kk B.ll (κ + n) ω) *
              lv q (B.y ω) κ := by
              rw [hch, ← mul_assoc, e2]
          _ = _ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ω _ => ?_
              have h1 : E ω * inI B.kk B.ll (κ + n) ω * rr d ^ n =
                  E ω * (if κ ≤ κ + n ∧ κ + n < B.ll ω then rr d ^ (κ + n - κ) else 0) := by
                rw [show κ + n - κ = n by omega]
                simp only [hE, ev, inI]
                by_cases hk : B.kk ω = κ
                · rw [hk]; split_ifs <;> simp
                · simp [hk]
              linear_combination (B.P ω * A₀ ω * (-1 : ℝ) ^ κ * lv q (B.y ω) κ) * h1
    simp only [seg, geo, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => hs s
  -- the second moment of the conditional mean
  have hW : ∑ ω, B.P ω * (E ω * ((-1 : ℝ) ^ κ * lv q (B.y ω) κ * B.geo κ K ω) ^ 2) ≤
      9 * chi q * ∑ ω, B.P ω * E ω := by
    have hu := B.unif (fun a => q a ^ 2) κ (T := fun ω => E ω * B.geo κ K ω ^ 2)
      (fun π ω => by
        show E (B.glob π ω) * B.geo κ K (B.glob π ω) ^ 2 = E ω * B.geo κ K ω ^ 2
        rw [hEc.2 π ω, B.geo_glob])
      (fun ω h => B.geo_ne_zero (fun h0 => h (by rw [h0]; simp)))
    have e : ∑ ω, B.P ω * (E ω * ((-1 : ℝ) ^ κ * lv q (B.y ω) κ * B.geo κ K ω) ^ 2) =
        chi q * ∑ ω, B.P ω * (E ω * B.geo κ K ω ^ 2) := by
      unfold chi
      rw [div_mul_eq_mul_div, ← hu, mul_div_cancel_left₀ _ hd0]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [← lv_mul_self]
      have : ((-1 : ℝ) ^ κ) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
      linear_combination (B.P ω * E ω * (lv q (B.y ω) κ) ^ 2 * B.geo κ K ω ^ 2) * this
    rw [e, mul_comm 9, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (chi_nonneg q)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    have h1 := B.geo_nonneg hd2 κ K ω
    have h2 := B.geo_le hd κ K ω
    have h9 : B.geo κ K ω ^ 2 ≤ 9 := by nlinarith
    have h3 := mul_nonneg (B.P_nonneg ω) (hE0 ω)
    nlinarith
  -- the second moment of the segment
  have hS : chi q * ∑ ω, B.P ω * (E ω * len B.kk B.ll K ω) ≤
      ∑ ω, B.P ω * (E ω * B.seg B.kk B.ll K q ω ^ 2) := by
    set I₁ : Ω → ℕ := fun ω => if B.kk ω = κ then B.ll ω else B.kk ω with hI
    have hI₁ : B.Coarse I₁ :=
      ⟨fun j a b ω => by simp only [hI]; rw [B.loc_kk, B.loc_ll],
        fun π ω => by simp only [hI]; rw [B.glob_kk, B.glob_ll]⟩
    have hin : ∀ s ω, inI B.kk I₁ s ω = E ω * inI B.kk B.ll s ω := by
      intro s ω
      simp only [hI, hE, ev, inI]
      by_cases hk : B.kk ω = κ
      · simp [hk]
      · rw [ite_eq_right hk, ite_eq_right hk, zero_mul, ite_eq_right]; omega
    have h := B.seg_sq_ge hd2 hq B.coarse_kk hI₁ (fun ω => le_rfl)
      (fun ω => by simp only [hI]; split_ifs; exacts [le_rfl, hkl ω]) K
    have e1 : ∀ ω, len B.kk I₁ K ω = E ω * len B.kk B.ll K ω := fun ω => by
      rw [len, len, Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => hin s ω
    have e2 : ∀ ω, B.seg B.kk I₁ K q ω = E ω * B.seg B.kk B.ll K q ω := fun ω => by
      rw [seg, seg, Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by rw [hin, mul_assoc]
    simp only [e1, e2] at h
    refine h.trans (le_of_eq (Finset.sum_congr rfl fun ω _ => ?_))
    rw [mul_pow, pow_two (E ω), hEE]
  have key : ∑ ω, B.P ω * (E ω * (B.seg B.kk B.ll K q ω - A₀ ω) ^ 2) =
      ∑ ω, B.P ω * (E ω * B.seg B.kk B.ll K q ω ^ 2) -
        ∑ ω, B.P ω * (E ω * ((-1 : ℝ) ^ κ * lv q (B.y ω) κ * B.geo κ K ω) ^ 2) +
        ∑ ω, B.P ω * (E ω * (A₀ ω - (-1 : ℝ) ^ κ * lv q (B.y ω) κ * B.geo κ K ω) ^ 2) := by
    have h2 : ∑ ω, B.P ω * (E ω * A₀ ω) * B.seg B.kk B.ll K q ω -
        ∑ ω, B.P ω * (E ω * A₀ ω) * ((-1 : ℝ) ^ κ * lv q (B.y ω) κ * B.geo κ K ω) = 0 := by
      rw [hcross, sub_self]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← sub_eq_zero]
    rw [← Finset.sum_sub_distrib] at h2 ⊢
    have h3 : (-2 : ℝ) * ∑ ω, (B.P ω * (E ω * A₀ ω) * B.seg B.kk B.ll K q ω -
        B.P ω * (E ω * A₀ ω) * ((-1 : ℝ) ^ κ * lv q (B.y ω) κ * B.geo κ K ω)) = 0 := by
      rw [h2, mul_zero]
    rw [← h3, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ => by ring
  have hpos : 0 ≤ ∑ ω, B.P ω *
      (E ω * (A₀ ω - (-1 : ℝ) ^ κ * lv q (B.y ω) κ * B.geo κ K ω) ^ 2) :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (B.P_nonneg ω) (mul_nonneg (hE0 ω) (sq_nonneg _))
  rw [key, mul_sub]
  linarith

/-- Lower bound for the second moment of the alternating sum along the free part of the branch
minus a function of the data fixed by the recolourings below the branch: the fluctuations of the
colours of the free part cannot be compensated. -/
theorem seg_sub_sq_ge (hd : 3 ≤ d) {q : Fin d → ℝ} (hq : ∑ a, q a = 0)
    (hkl : ∀ ω, B.kk ω ≤ B.ll ω) {K : ℕ} (hK : ∀ ω, B.ll ω ≤ K) {A₀ : Ω → ℝ} (hA : B.Rich A₀) :
    chi q * (∑ ω, B.P ω * len B.kk B.ll K ω - 9 * ∑ ω, B.P ω) ≤
      ∑ ω, B.P ω * (B.seg B.kk B.ll K q ω - A₀ ω) ^ 2 := by
  have hsum : ∀ F : Ω → ℝ, ∑ κ ∈ range (K + 1), ∑ ω, B.P ω * (B.ev κ ω * F ω) =
      ∑ ω, B.P ω * F ω := by
    intro F
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul, B.sum_ev ((hkl ω).trans (hK ω)), one_mul]
  have h := Finset.sum_le_sum fun κ (_ : κ ∈ range (K + 1)) => B.low_fixed hd hq hkl K hA κ
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, hsum] at h
  have h1 := hsum fun _ => 1
  simp only [mul_one] at h1
  rwa [h1] at h

end Lower

end Branch

end Kpz.Singlet
