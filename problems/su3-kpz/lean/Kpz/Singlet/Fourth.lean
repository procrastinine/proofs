import Kpz.Singlet.Branch

/-! Fourth moments of alternating sums of charges along a segment of a branch (lem:colour-chain,
the moment bound for `s = 4`).

Along a branch the signed charges `φ_s = (-1)^s q(η_s)` of the colours satisfy
`E[φ_s | η_0, …, η_{s-1}] = r φ_{s-1}` with `r = 1/(d-1)` (`Kpz.Singlet.Branch.m1`), so that
`Δ_s = (φ_s - r φ_{s-1}) / (1 - r)` are martingale differences (proof of lem:colour-chain) and the alternating sum
along a segment differs from the martingale `Σ Δ_s` by a bounded term. Expanding the fourth power
of the martingale step by step gives `E[S⁴] ≤ C (Σ_a q_a²)² E[M²]` for the alternating sum `S`
along a segment of length `M` whose ends are invariant under the recolourings. This elementary
recursion replaces the Azuma--Hoeffding inequality of the manuscript for the fourth moment. -/

noncomputable section
open Finset

namespace Kpz.Singlet

variable {d : ℕ}

theorem lv_sq_le (q : Fin d → ℝ) (v : List (Fin d)) (i : ℕ) : lv q v i ^ 2 ≤ ∑ a, q a ^ 2 := by
  by_cases h : i < v.length
  · rw [lv_of_lt h]
    exact Finset.single_le_sum (f := fun a => q a ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ _)
  · rw [lv_of_le (by omega)]
    have := Finset.sum_nonneg fun a (_ : a ∈ (Finset.univ : Finset (Fin d))) => sq_nonneg (q a)
    simpa using this

namespace Branch

variable {Ω : Type*} [Fintype Ω] (B : Branch d Ω)

/-- The expectation with respect to the weights of the branch. -/
def ex (f : Ω → ℝ) : ℝ := ∑ ω, B.P ω * f ω

theorem ex_mono {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : B.ex f ≤ B.ex g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (B.P_nonneg ω)

theorem ex_add (f g : Ω → ℝ) : B.ex (fun ω => f ω + g ω) = B.ex f + B.ex g := by
  unfold ex
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ => mul_add _ _ _

theorem ex_mul_left (c : ℝ) (f : Ω → ℝ) : B.ex (fun ω => c * f ω) = c * B.ex f := by
  unfold ex
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by ring

theorem ex_nonneg {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ B.ex f :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (B.P_nonneg ω) (h ω)

/-- The signed charge of the letter at depth `s` of the branch. -/
def phi (q : Fin d → ℝ) (s : ℕ) (ω : Ω) : ℝ := (-1 : ℝ) ^ s * lv q (B.y ω) s

theorem phi_sq_le (q : Fin d → ℝ) (s : ℕ) (ω : Ω) : B.phi q s ω ^ 2 ≤ ∑ a, q a ^ 2 := by
  unfold phi
  rw [mul_pow, ← pow_mul, mul_comm s 2, pow_mul, neg_one_sq, one_pow, one_mul]
  exact lv_sq_le q _ s

theorem phi_loc (q : Fin d → ℝ) {s j : ℕ} (h : s ≤ j) (a b : Fin d) (ω : Ω) :
    B.phi q s (B.loc j a b ω) = B.phi q s ω := by
  unfold phi
  rw [B.lv_loc q h]

section Segment

variable (I₀ I₁ : Ω → ℕ)

/-- The signed charge at the previous depth, if it belongs to the segment. -/
def prv (q : Fin d → ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | k + 1, ω => inI I₀ I₁ k ω * B.phi q k ω

/-- The martingale difference at depth `k` of the segment (proof of lem:colour-chain). -/
def dm (q : Fin d → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  inI I₀ I₁ k ω * ((B.phi q k ω - rr d * B.prv I₀ I₁ q k ω) / (1 - rr d))

/-- The martingale of the segment. -/
def mart (q : Fin d → ℝ) (k : ℕ) (ω : Ω) : ℝ := ∑ j ∈ range k, B.dm I₀ I₁ q j ω

theorem prv_sq_le (q : Fin d → ℝ) (k : ℕ) (ω : Ω) : B.prv I₀ I₁ q k ω ^ 2 ≤ ∑ a, q a ^ 2 := by
  cases k with
  | zero =>
    have := Finset.sum_nonneg fun a (_ : a ∈ (Finset.univ : Finset (Fin d))) => sq_nonneg (q a)
    simpa [prv] using this
  | succ k =>
    have h1 := B.phi_sq_le q k ω
    have h2 := inI_nonneg I₀ I₁ k ω
    have h3 := inI_le_one I₀ I₁ k ω
    show (inI I₀ I₁ k ω * B.phi q k ω) ^ 2 ≤ _
    rw [mul_pow]
    have h4 : inI I₀ I₁ k ω ^ 2 ≤ 1 := pow_le_one₀ h2 h3
    calc inI I₀ I₁ k ω ^ 2 * B.phi q k ω ^ 2 ≤ 1 * B.phi q k ω ^ 2 :=
          mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h1

theorem dm_sq_le (hd : 3 ≤ d) (q : Fin d → ℝ) (k : ℕ) (ω : Ω) :
    B.dm I₀ I₁ q k ω ^ 2 ≤ 10 * (∑ a, q a ^ 2) * inI I₀ I₁ k ω := by
  have hr0 := rr_nonneg (show 2 ≤ d by omega)
  have hr1 := rr_le_half hd
  have hx := B.phi_sq_le q k ω
  have hy := B.prv_sq_le I₀ I₁ q k ω
  have hQ : 0 ≤ ∑ a, q a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg (q a)
  unfold dm
  generalize B.phi q k ω = x at hx
  generalize B.prv I₀ I₁ q k ω = y at hy
  generalize rr d = r at hr0 hr1
  generalize ∑ a, q a ^ 2 = Q at hx hy hQ
  have h1 : (x - r * y) ^ 2 ≤ 2 * x ^ 2 + 2 * (r * y) ^ 2 := by nlinarith [sq_nonneg (x + r * y)]
  have h2 : (r * y) ^ 2 ≤ 1 / 4 * Q := by
    rw [mul_pow]
    have : r ^ 2 ≤ 1 / 4 := by nlinarith
    calc r ^ 2 * y ^ 2 ≤ 1 / 4 * y ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg y)
      _ ≤ 1 / 4 * Q := mul_le_mul_of_nonneg_left hy (by norm_num)
  have h3 : 1 / 4 ≤ (1 - r) ^ 2 := by nlinarith
  have h4 : ((x - r * y) / (1 - r)) ^ 2 ≤ 10 * Q := by
    rw [div_pow, div_le_iff₀ (by nlinarith)]
    nlinarith [mul_le_mul_of_nonneg_left h3 hQ]
  unfold inI
  split_ifs
  · rw [one_mul, mul_one]; exact h4
  · simp

variable {I₀ I₁}

theorem inI_loc (h₀ : B.Rich I₀) (h₁ : B.Rich I₁) (s j : ℕ) (a b : Fin d) (ω : Ω) :
    inI I₀ I₁ s (B.loc j a b ω) = inI I₀ I₁ s ω := by
  unfold inI
  rw [h₀ j a b ω, h₁ j a b ω]

theorem prv_loc (h₀ : B.Rich I₀) (h₁ : B.Rich I₁) (q : Fin d → ℝ) {k j : ℕ} (h : k ≤ j + 1)
    (a b : Fin d) (ω : Ω) : B.prv I₀ I₁ q k (B.loc j a b ω) = B.prv I₀ I₁ q k ω := by
  cases k with
  | zero => rfl
  | succ k =>
    show inI I₀ I₁ k (B.loc j a b ω) * B.phi q k (B.loc j a b ω) = inI I₀ I₁ k ω * B.phi q k ω
    rw [B.inI_loc h₀ h₁, B.phi_loc q (by omega)]

theorem dm_loc (h₀ : B.Rich I₀) (h₁ : B.Rich I₁) (q : Fin d → ℝ) {k j : ℕ} (h : k ≤ j)
    (a b : Fin d) (ω : Ω) : B.dm I₀ I₁ q k (B.loc j a b ω) = B.dm I₀ I₁ q k ω := by
  unfold dm
  rw [B.inI_loc h₀ h₁, B.phi_loc q h, B.prv_loc h₀ h₁ q (by omega)]

theorem mart_loc (h₀ : B.Rich I₀) (h₁ : B.Rich I₁) (q : Fin d → ℝ) {k j : ℕ} (h : k ≤ j + 1)
    (a b : Fin d) (ω : Ω) : B.mart I₀ I₁ q k (B.loc j a b ω) = B.mart I₀ I₁ q k ω := by
  unfold mart
  exact Finset.sum_congr rfl fun i hi =>
    B.dm_loc h₀ h₁ q (by have := Finset.mem_range.1 hi; omega) a b ω

theorem mart_ne_zero {q : Fin d → ℝ} {k : ℕ} {ω : Ω} (h : B.mart I₀ I₁ q k ω ≠ 0) :
    I₀ ω < k := by
  obtain ⟨j, hj, hj0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 : inI I₀ I₁ j ω ≠ 0 := fun h0 => hj0 (by unfold dm; rw [h0, zero_mul])
  have := (inI_ne_zero h1).1
  have := Finset.mem_range.1 hj
  omega

/-- The martingale property: the difference at depth `k + 1` is orthogonal to the functions of
the branch up to depth `k`. -/
theorem dm_orth (hd : 2 ≤ d) {q : Fin d → ℝ} (hq : ∑ a, q a = 0) (h₀ : B.Rich I₀)
    (h₁ : B.Rich I₁) (hk : ∀ ω, B.kk ω ≤ I₀ ω) (hl : ∀ ω, I₁ ω ≤ B.ll ω) (k : ℕ) {T : Ω → ℝ}
    (hT : ∀ a b ω, T (B.loc k a b ω) = T ω) (hsupp : ∀ ω, T ω ≠ 0 → I₀ ω ≤ k) :
    B.ex (fun ω => T ω * B.dm I₀ I₁ q (k + 1) ω) = 0 := by
  have hinv : ∀ a b ω, (fun ω => T ω * inI I₀ I₁ (k + 1) ω) (B.loc k a b ω) =
      (fun ω => T ω * inI I₀ I₁ (k + 1) ω) ω := fun a b ω => by
    show T (B.loc k a b ω) * inI I₀ I₁ (k + 1) (B.loc k a b ω) = T ω * inI I₀ I₁ (k + 1) ω
    rw [hT, B.inI_loc h₀ h₁]
  have hs' : ∀ ω, (fun ω => T ω * inI I₀ I₁ (k + 1) ω) ω ≠ 0 → B.kk ω ≤ k ∧ k + 1 < B.ll ω :=
    fun ω h => by
      have h1 : T ω ≠ 0 := left_ne_zero_of_mul h
      have h2 := inI_ne_zero (right_ne_zero_of_mul h)
      exact ⟨(hk ω).trans (hsupp ω h1), lt_of_lt_of_le h2.2 (hl ω)⟩
  have hm := B.m1' hd hq k hinv hs'
  have e : ∀ ω, B.P ω * (T ω * B.dm I₀ I₁ q (k + 1) ω) =
      ((-1) ^ (k + 1) / (1 - rr d)) *
        (B.P ω * (T ω * inI I₀ I₁ (k + 1) ω) * lv q (B.y ω) (k + 1)) -
      (rr d * (-1) ^ k / (1 - rr d)) * (B.P ω * (T ω * inI I₀ I₁ (k + 1) ω) * lv q (B.y ω) k) := by
    intro ω
    by_cases h1 : T ω = 0
    · rw [h1]; ring
    by_cases h2 : inI I₀ I₁ (k + 1) ω = 0
    · unfold dm; rw [h2]; ring
    have h3 : inI I₀ I₁ k ω = 1 := by
      have a1 := inI_ne_zero h2
      have a2 := hsupp ω h1
      unfold inI
      rw [ite_eq_left (show I₀ ω ≤ k ∧ k < I₁ ω from ⟨a2, by omega⟩)]
    show B.P ω * (T ω * (inI I₀ I₁ (k + 1) ω * ((B.phi q (k + 1) ω -
      rr d * (inI I₀ I₁ k ω * B.phi q k ω)) / (1 - rr d)))) = _
    rw [h3]
    unfold phi
    ring
  unfold ex
  rw [Finset.sum_congr rfl fun ω _ => e ω, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hm, pow_succ]
  ring

/-- The martingale differences are orthogonal to the functions of the earlier part of the
branch which vanish before the segment starts. -/
theorem dm_cross (hd : 2 ≤ d) {q : Fin d → ℝ} (hq : ∑ a, q a = 0) (h₀ : B.Rich I₀)
    (h₁ : B.Rich I₁) (hk : ∀ ω, B.kk ω ≤ I₀ ω) (hl : ∀ ω, I₁ ω ≤ B.ll ω) (k : ℕ) {G : Ω → ℝ}
    (hG : ∀ j, k ≤ j + 1 → ∀ a b ω, G (B.loc j a b ω) = G ω) (hG0 : ∀ ω, G ω ≠ 0 → I₀ ω < k) :
    B.ex (fun ω => G ω * B.dm I₀ I₁ q k ω) = 0 := by
  cases k with
  | zero =>
    refine Finset.sum_eq_zero fun ω _ => ?_
    have : G ω = 0 := by
      by_contra h
      exact absurd (hG0 ω h) (by omega)
    show B.P ω * (G ω * B.dm I₀ I₁ q 0 ω) = 0
    rw [this]; ring
  | succ k =>
    exact B.dm_orth hd hq h₀ h₁ hk hl k (hG k le_rfl) fun ω h => by have := hG0 ω h; omega

/-- The second moment of the martingale, with a weight invariant under the recolourings. -/
theorem mart_sq_le (hd : 3 ≤ d) {q : Fin d → ℝ} (hq : ∑ a, q a = 0) (h₀ : B.Rich I₀)
    (h₁ : B.Rich I₁) (hk : ∀ ω, B.kk ω ≤ I₀ ω) (hl : ∀ ω, I₁ ω ≤ B.ll ω) {T : Ω → ℝ}
    (hT : B.Rich T) (hT0 : ∀ ω, 0 ≤ T ω) (k : ℕ) :
    B.ex (fun ω => T ω * B.mart I₀ I₁ q k ω ^ 2) ≤
      10 * (∑ a, q a ^ 2) * B.ex (fun ω => T ω * len I₀ I₁ k ω) := by
  have hQ : 0 ≤ ∑ a, q a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg (q a)
  induction k with
  | zero =>
    have e1 : (fun ω => T ω * B.mart I₀ I₁ q 0 ω ^ 2) = fun _ => 0 := by
      funext ω; simp [mart]
    have e2 : (fun ω => T ω * len I₀ I₁ 0 ω) = fun _ => 0 := by
      funext ω; simp [len]
    rw [e1, e2]
    simp [ex]
  | succ k ih =>
    have hcross := B.dm_cross (show 2 ≤ d by omega) hq h₀ h₁ hk hl k
      (G := fun ω => T ω * B.mart I₀ I₁ q k ω)
      (fun j hj a b ω => by
        show T (B.loc j a b ω) * B.mart I₀ I₁ q k (B.loc j a b ω) = T ω * B.mart I₀ I₁ q k ω
        rw [hT j a b ω, B.mart_loc h₀ h₁ q hj])
      (fun ω h => B.mart_ne_zero (right_ne_zero_of_mul h))
    have hpt : ∀ ω, T ω * B.mart I₀ I₁ q (k + 1) ω ^ 2 ≤
        T ω * B.mart I₀ I₁ q k ω ^ 2 + (2 * (T ω * B.mart I₀ I₁ q k ω * B.dm I₀ I₁ q k ω) +
          10 * (∑ a, q a ^ 2) * (T ω * inI I₀ I₁ k ω)) := by
      intro ω
      have h1 : B.mart I₀ I₁ q (k + 1) ω = B.mart I₀ I₁ q k ω + B.dm I₀ I₁ q k ω := by
        unfold mart; rw [Finset.sum_range_succ]
      have h2 := mul_le_mul_of_nonneg_left (B.dm_sq_le I₀ I₁ hd q k ω) (hT0 ω)
      rw [h1]
      nlinarith
    have hlen : (fun ω => T ω * len I₀ I₁ (k + 1) ω) =
        fun ω => T ω * len I₀ I₁ k ω + T ω * inI I₀ I₁ k ω := by
      funext ω
      unfold len
      rw [Finset.sum_range_succ, mul_add]
    refine (B.ex_mono hpt).trans ?_
    rw [B.ex_add, B.ex_add, B.ex_mul_left, B.ex_mul_left, hcross, hlen, B.ex_add]
    linarith

/-- The fourth moment of the martingale. -/
theorem mart_four_le (hd : 3 ≤ d) {q : Fin d → ℝ} (hq : ∑ a, q a = 0) (h₀ : B.Rich I₀)
    (h₁ : B.Rich I₁) (hk : ∀ ω, B.kk ω ≤ I₀ ω) (hl : ∀ ω, I₁ ω ≤ B.ll ω) (k : ℕ) :
    B.ex (fun ω => B.mart I₀ I₁ q k ω ^ 4) ≤
      100 * (∑ a, q a ^ 2) ^ 2 *
        B.ex (fun ω => 4 * len I₀ I₁ k ω ^ 2 + 3 * len I₀ I₁ k ω) := by
  have hQ : 0 ≤ ∑ a, q a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg (q a)
  induction k with
  | zero =>
    have e1 : (fun ω => B.mart I₀ I₁ q 0 ω ^ 4) = fun _ => 0 := by
      funext ω; simp [mart]
    have e2 : (fun ω => 4 * len I₀ I₁ 0 ω ^ 2 + 3 * len I₀ I₁ 0 ω) = fun _ => 0 := by
      funext ω; simp [len]
    rw [e1, e2]
    simp [ex]
  | succ k ih =>
    have hcross := B.dm_cross (show 2 ≤ d by omega) hq h₀ h₁ hk hl k
      (G := fun ω => B.mart I₀ I₁ q k ω ^ 3)
      (fun j hj a b ω => by
        show B.mart I₀ I₁ q k (B.loc j a b ω) ^ 3 = B.mart I₀ I₁ q k ω ^ 3
        rw [B.mart_loc h₀ h₁ q hj])
      (fun ω h => B.mart_ne_zero fun h0 => h (by rw [h0]; norm_num))
    have hsq := B.mart_sq_le hd hq h₀ h₁ hk hl (T := inI I₀ I₁ k)
      (fun j a b ω => B.inI_loc h₀ h₁ k j a b ω) (fun ω => inI_nonneg I₀ I₁ k ω) k
    have hpt : ∀ ω, B.mart I₀ I₁ q (k + 1) ω ^ 4 ≤
        B.mart I₀ I₁ q k ω ^ 4 + (4 * (B.mart I₀ I₁ q k ω ^ 3 * B.dm I₀ I₁ q k ω) +
          (80 * (∑ a, q a ^ 2) * (inI I₀ I₁ k ω * B.mart I₀ I₁ q k ω ^ 2) +
            300 * (∑ a, q a ^ 2) ^ 2 * inI I₀ I₁ k ω)) := by
      intro ω
      have h1 : B.mart I₀ I₁ q (k + 1) ω = B.mart I₀ I₁ q k ω + B.dm I₀ I₁ q k ω := by
        unfold mart; rw [Finset.sum_range_succ]
      have hDu := B.dm_sq_le I₀ I₁ hd q k ω
      have hi := inI_mul_self I₀ I₁ k ω
      rw [h1]
      generalize B.mart I₀ I₁ q k ω = m
      generalize B.dm I₀ I₁ q k ω = D at hDu
      generalize inI I₀ I₁ k ω = i at hDu hi
      generalize ∑ a, q a ^ 2 = Q at hDu
      have e1 : (m + D) ^ 4 = m ^ 4 + 4 * m ^ 3 * D + 8 * m ^ 2 * D ^ 2 + 3 * D ^ 4 -
          2 * D ^ 2 * (m - D) ^ 2 := by ring
      have e2 : 0 ≤ 2 * D ^ 2 * (m - D) ^ 2 := by positivity
      have e3 : m ^ 2 * D ^ 2 ≤ m ^ 2 * (10 * Q * i) := mul_le_mul_of_nonneg_left hDu (sq_nonneg m)
      have e4 : D ^ 4 ≤ (10 * Q * i) ^ 2 := by
        rw [show D ^ 4 = (D ^ 2) ^ 2 by ring]
        exact pow_le_pow_left₀ (sq_nonneg D) hDu 2
      have e5 : (10 * Q * i) ^ 2 = 100 * Q ^ 2 * i := by
        rw [mul_pow, mul_pow, pow_two i, hi]; ring
      rw [e5] at e4
      linarith
    have hlen : ∀ ω, 4 * len I₀ I₁ k ω ^ 2 + 3 * len I₀ I₁ k ω +
        (8 * (inI I₀ I₁ k ω * len I₀ I₁ k ω) + 3 * inI I₀ I₁ k ω) ≤
        4 * len I₀ I₁ (k + 1) ω ^ 2 + 3 * len I₀ I₁ (k + 1) ω := by
      intro ω
      have h1 : len I₀ I₁ (k + 1) ω = len I₀ I₁ k ω + inI I₀ I₁ k ω := by
        unfold len; rw [Finset.sum_range_succ]
      have hi := inI_mul_self I₀ I₁ k ω
      have hi0 := inI_nonneg I₀ I₁ k ω
      rw [h1]
      nlinarith
    have hmono := B.ex_mono hlen
    rw [B.ex_add (fun ω => 4 * len I₀ I₁ k ω ^ 2 + 3 * len I₀ I₁ k ω),
      B.ex_add (fun ω => 8 * (inI I₀ I₁ k ω * len I₀ I₁ k ω)) (fun ω => 3 * inI I₀ I₁ k ω),
      B.ex_mul_left, B.ex_mul_left] at hmono
    refine (B.ex_mono hpt).trans ?_
    rw [B.ex_add, B.ex_add, B.ex_add, B.ex_mul_left, B.ex_mul_left, B.ex_mul_left, hcross]
    have hQ2 : 0 ≤ 100 * (∑ a, q a ^ 2) ^ 2 := by positivity
    have h5 := mul_le_mul_of_nonneg_left hmono hQ2
    have h6 := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 80 * ∑ a, q a ^ 2 by positivity)
    nlinarith

variable (I₀ I₁)

omit [Fintype Ω] in
theorem len_nonneg (K : ℕ) (ω : Ω) : 0 ≤ len I₀ I₁ K ω :=
  Finset.sum_nonneg fun s _ => inI_nonneg I₀ I₁ s ω

omit [Fintype Ω] in
theorem one_le_len {K : ℕ} {ω : Ω} (h : len I₀ I₁ K ω ≠ 0) : 1 ≤ len I₀ I₁ K ω := by
  obtain ⟨j, hj, hj0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 : inI I₀ I₁ j ω = 1 := by
    have := inI_ne_zero hj0
    unfold inI
    rw [ite_eq_left this]
  rw [← h1]
  exact Finset.single_le_sum (f := fun s => inI I₀ I₁ s ω) (fun s _ => inI_nonneg I₀ I₁ s ω) hj

/-- The alternating sum along the segment differs from the martingale by a bounded term. -/
theorem mart_sub_seg (hd : 3 ≤ d) (q : Fin d → ℝ) (ω : Ω) (k : ℕ) :
    (B.mart I₀ I₁ q k ω - B.seg I₀ I₁ k q ω) ^ 2 ≤ ∑ a, q a ^ 2 ∧
    (len I₀ I₁ k ω = 0 → B.mart I₀ I₁ q k ω - B.seg I₀ I₁ k q ω = 0) ∧
    (k ≤ I₀ ω → B.mart I₀ I₁ q k ω - B.seg I₀ I₁ k q ω = 0) ∧
    (∀ j, k = j + 1 → inI I₀ I₁ j ω = 1 →
      B.mart I₀ I₁ q k ω - B.seg I₀ I₁ k q ω = rr d / (1 - rr d) * B.phi q j ω) := by
  have hr0 := rr_nonneg (show 2 ≤ d by omega)
  have hr1 := rr_le_half hd
  have hr : (1 : ℝ) - rr d ≠ 0 := by linarith
  have hρ0 : 0 ≤ rr d / (1 - rr d) := div_nonneg hr0 (by linarith)
  have hρ1 : rr d / (1 - rr d) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hQ : 0 ≤ ∑ a, q a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg (q a)
  induction k with
  | zero =>
    have e : B.mart I₀ I₁ q 0 ω - B.seg I₀ I₁ 0 q ω = 0 := by simp [mart, seg]
    refine ⟨by rw [e]; simpa using hQ, fun _ => e, fun _ => e, fun j hj => by omega⟩
  | succ k ih =>
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ih
    have hstep : B.mart I₀ I₁ q (k + 1) ω - B.seg I₀ I₁ (k + 1) q ω =
        (B.mart I₀ I₁ q k ω - B.seg I₀ I₁ k q ω) +
          (B.dm I₀ I₁ q k ω - inI I₀ I₁ k ω * B.phi q k ω) := by
      unfold mart seg phi
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      ring
    have hlen : len I₀ I₁ (k + 1) ω = len I₀ I₁ k ω + inI I₀ I₁ k ω := by
      unfold len; rw [Finset.sum_range_succ]
    by_cases hI : I₀ ω ≤ k ∧ k < I₁ ω
    · have h1 : inI I₀ I₁ k ω = 1 := by unfold inI; rw [ite_eq_left hI]
      have key : B.mart I₀ I₁ q (k + 1) ω - B.seg I₀ I₁ (k + 1) q ω =
          rr d / (1 - rr d) * B.phi q k ω := by
        rw [hstep]
        cases k with
        | zero =>
          have e : B.mart I₀ I₁ q 0 ω - B.seg I₀ I₁ 0 q ω = 0 := by simp [mart, seg]
          rw [e]
          unfold dm
          rw [h1]
          show 0 + (1 * ((B.phi q 0 ω - rr d * 0) / (1 - rr d)) - 1 * B.phi q 0 ω) = _
          field_simp
          ring
        | succ j =>
          by_cases hj : I₀ ω ≤ j ∧ j < I₁ ω
          · have h2 : inI I₀ I₁ j ω = 1 := by unfold inI; rw [ite_eq_left hj]
            rw [ih4 j rfl h2]
            unfold dm
            rw [h1]
            show rr d / (1 - rr d) * B.phi q j ω + (1 * ((B.phi q (j + 1) ω -
              rr d * (inI I₀ I₁ j ω * B.phi q j ω)) / (1 - rr d)) - 1 * B.phi q (j + 1) ω) = _
            rw [h2]
            field_simp
            ring
          · have h2 : inI I₀ I₁ j ω = 0 := by unfold inI; rw [ite_eq_right hj]
            rw [ih3 (by omega)]
            unfold dm
            rw [h1]
            show 0 + (1 * ((B.phi q (j + 1) ω -
              rr d * (inI I₀ I₁ j ω * B.phi q j ω)) / (1 - rr d)) - 1 * B.phi q (j + 1) ω) = _
            rw [h2]
            field_simp
            ring
      refine ⟨?_, fun h => ?_, fun h => by omega, fun j hj _ => ?_⟩
      · rw [key, mul_pow]
        have h2 : (rr d / (1 - rr d)) ^ 2 ≤ 1 := pow_le_one₀ hρ0 hρ1
        calc (rr d / (1 - rr d)) ^ 2 * B.phi q k ω ^ 2 ≤ 1 * B.phi q k ω ^ 2 :=
              mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
          _ ≤ _ := by rw [one_mul]; exact B.phi_sq_le q k ω
      · exfalso
        have := len_nonneg I₀ I₁ k ω
        rw [hlen, h1] at h
        linarith
      · obtain rfl : j = k := by omega
        exact key
    · have h0 : inI I₀ I₁ k ω = 0 := by unfold inI; rw [ite_eq_right hI]
      have key : B.mart I₀ I₁ q (k + 1) ω - B.seg I₀ I₁ (k + 1) q ω =
          B.mart I₀ I₁ q k ω - B.seg I₀ I₁ k q ω := by
        rw [hstep]
        unfold dm
        rw [h0]
        ring
      rw [key]
      refine ⟨ih1, fun h => ih2 (by rw [hlen, h0, add_zero] at h; exact h),
        fun h => ih3 (by omega), fun j hj hj1 => ?_⟩
      obtain rfl : j = k := by omega
      rw [h0] at hj1
      exact absurd hj1 (by norm_num)

variable {I₀ I₁}

/-- lem:colour-chain for `s = 4`: the fourth moment of the alternating sum of charges
along a segment of a branch is at most a constant times `(Σ_a q_a²)²` times the second moment of
the length of the segment. -/
theorem seg_four_le (hd : 3 ≤ d) {q : Fin d → ℝ} (hq : ∑ a, q a = 0) (h₀ : B.Rich I₀)
    (h₁ : B.Rich I₁) (hk : ∀ ω, B.kk ω ≤ I₀ ω) (hl : ∀ ω, I₁ ω ≤ B.ll ω) (K : ℕ) :
    ∑ ω, B.P ω * B.seg I₀ I₁ K q ω ^ 4 ≤
      5608 * (∑ a, q a ^ 2) ^ 2 * ∑ ω, B.P ω * len I₀ I₁ K ω ^ 2 := by
  have hQ : 0 ≤ ∑ a, q a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg (q a)
  have hm := B.mart_four_le hd hq h₀ h₁ hk hl K
  have hpt : ∀ ω, B.seg I₀ I₁ K q ω ^ 4 ≤ 8 * B.mart I₀ I₁ q K ω ^ 4 +
      8 * (∑ a, q a ^ 2) ^ 2 * len I₀ I₁ K ω ^ 2 := by
    intro ω
    obtain ⟨r1, r2, -, -⟩ := B.mart_sub_seg I₀ I₁ hd q ω K
    set R := B.mart I₀ I₁ q K ω - B.seg I₀ I₁ K q ω with hR
    have hR4 : R ^ 4 ≤ (∑ a, q a ^ 2) ^ 2 * len I₀ I₁ K ω ^ 2 := by
      by_cases h0 : len I₀ I₁ K ω = 0
      · rw [r2 h0, h0]; norm_num
      · have h1 := one_le_len I₀ I₁ h0
        have h2 : R ^ 4 ≤ (∑ a, q a ^ 2) ^ 2 := by
          rw [show R ^ 4 = (R ^ 2) ^ 2 by ring]
          exact pow_le_pow_left₀ (sq_nonneg R) r1 2
        have h3 : (1 : ℝ) ≤ len I₀ I₁ K ω ^ 2 := by nlinarith
        calc R ^ 4 ≤ (∑ a, q a ^ 2) ^ 2 * 1 := by rw [mul_one]; exact h2
          _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
    have e : B.seg I₀ I₁ K q ω = B.mart I₀ I₁ q K ω - R := by rw [hR]; ring
    rw [e]
    have h1 : (B.mart I₀ I₁ q K ω - R) ^ 2 ≤ 2 * (B.mart I₀ I₁ q K ω ^ 2 + R ^ 2) := by
      nlinarith [sq_nonneg (B.mart I₀ I₁ q K ω + R)]
    have h2 : (B.mart I₀ I₁ q K ω - R) ^ 4 ≤ (2 * (B.mart I₀ I₁ q K ω ^ 2 + R ^ 2)) ^ 2 := by
      rw [show (B.mart I₀ I₁ q K ω - R) ^ 4 = ((B.mart I₀ I₁ q K ω - R) ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (sq_nonneg _) h1 2
    nlinarith [sq_nonneg (B.mart I₀ I₁ q K ω ^ 2 - R ^ 2)]
  have hlen : ∀ ω, 4 * len I₀ I₁ K ω ^ 2 + 3 * len I₀ I₁ K ω ≤ 7 * len I₀ I₁ K ω ^ 2 := by
    intro ω
    by_cases h0 : len I₀ I₁ K ω = 0
    · rw [h0]; norm_num
    · have h1 := one_le_len I₀ I₁ h0
      nlinarith
  have h1 := B.ex_mono hpt
  have h2 := B.ex_mono hlen
  rw [B.ex_add, B.ex_mul_left, B.ex_mul_left] at h1
  rw [B.ex_mul_left] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 100 * (∑ a, q a ^ 2) ^ 2 by positivity)
  show B.ex (fun ω => B.seg I₀ I₁ K q ω ^ 4) ≤ 5608 * (∑ a, q a ^ 2) ^ 2 *
    B.ex (fun ω => len I₀ I₁ K ω ^ 2)
  nlinarith

end Segment

end Branch

end Kpz.Singlet
