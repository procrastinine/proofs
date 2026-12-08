import Kpz.Singlet.Walk

/-!
# The colour chain along a branch (lem:colour-chain)

For a weighted family of branches with its recolouring symmetries (`Kpz.Singlet.Branch`) and
coarse data `T` (invariant under all recolourings) supported where the depths `s, …, s + M - 1`
lie between `kk` and `ll`:

* `Branch.sum_word`: the colours of the branch at the depths `s, …, s + M - 1` have, given `T`,
  the law of the stationary chain `P` of lem:walk (iii): the first colour is uniform and each next
  colour is uniform among the `d - 1` others, so an admissible sequence has the weight
  `d⁻¹(d-1)^{-(M-1)}` (`statW`);
* `Branch.seg_sq_eq`, eq:colour-variance: the alternating sum `𝒥 = Σ_{i<M} (-1)^i q(η_i)` of the
  charges of these colours has `E[𝒥²; T] = χ Σ_{i,i'<M} r^{|i-i'|} E[T]`, `r = 1/(d-1)`, and
  `Σ_{i,i'<M} r^{|i-i'|} = M + 2Σ_{h=1}^{M-1}(M-h)r^h ∈ [M, M/v]` (`sum_pow_dist_eq`,
  `le_sum_pow_dist`, `sum_pow_dist_le`).
-/

noncomputable section
open Finset

namespace Kpz.Singlet

variable {d : ℕ}

open Branch (rr rr_nonneg chi chi_nonneg)

/-- The weight of a colour sequence `c 0, …, c (M - 1)` under the stationary colour chain:
`d⁻¹(d-1)^{-(M-1)}` if consecutive colours differ, `0` otherwise. -/
def statW (d : ℕ) (c : ℕ → Fin d) : ℕ → ℝ
  | 0 => 1
  | 1 => 1 / d
  | M + 2 => (if c (M + 1) = c M then 0 else rr d) * statW d c (M + 1)

theorem statW_eq (c : ℕ → Fin d) (M : ℕ) :
    statW d c (M + 1) = (if ∀ i < M, c (i + 1) ≠ c i then 1 / d * rr d ^ M else 0) := by
  induction M with
  | zero => simp [statW]
  | succ M ih =>
    rw [statW, ih]
    by_cases h : c (M + 1) = c M
    · rw [if_pos h, zero_mul, if_neg fun h' => h' M (by omega) h]
    · rw [if_neg h]
      by_cases hall : ∀ i < M, c (i + 1) ≠ c i
      · rw [if_pos hall, if_pos fun i hi => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · exact hall i hi
          · exact h]
        ring
      · rw [if_neg hall, if_neg fun h' => hall fun i hi => h' i (by omega), mul_zero]

namespace Branch

variable {Ω : Type*} [Fintype Ω] (B : Branch d Ω)

/-- The indicator that the colours of the branch at the depths `s, …, s + M - 1` are
`c 0, …, c (M - 1)`. -/
def word (s M : ℕ) (c : ℕ → Fin d) (ω : Ω) : ℝ :=
  ∏ i ∈ range M, lv (ind (c i)) (B.y ω) (s + i)

theorem word_loc {s M j : ℕ} (h : s + M ≤ j + 1) (c : ℕ → Fin d) (a b : Fin d) (ω : Ω) :
    B.word s M c (B.loc j a b ω) = B.word s M c ω :=
  Finset.prod_congr rfl fun i hi => B.lv_loc _ (by simp only [mem_range] at hi; omega) a b ω

/-- **lem:colour-chain, the conditional law**: given coarse data, the colours of the branch at
the depths `s, …, s + M - 1` have the law of the stationary colour chain. -/
theorem sum_word (hd : 2 ≤ d) {T : Ω → ℝ} (hT : B.Coarse T) (s : ℕ) (c : ℕ → Fin d) :
    ∀ M : ℕ, (∀ ω, T ω ≠ 0 → B.kk ω ≤ s ∧ s + M ≤ B.ll ω) →
      ∑ ω, B.P ω * T ω * B.word s M c ω = statW d c M * ∑ ω, B.P ω * T ω
  | 0, _ => by simp [word, statW]
  | 1, h => by
      have hu := B.unif (ind (c 0)) s hT.2 (fun ω hω => by have := (h ω hω).2; omega)
      have hdR : (d : ℝ) ≠ 0 := by
        have : (2 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      have e : ∑ a, ind (c 0) a = 1 := by simp [ind]
      rw [e, one_mul] at hu
      simp only [word, range_one, prod_singleton, add_zero, statW]
      rw [← hu]; field_simp
  | M + 2, h => by
      have ih := sum_word hd hT s c (M + 1)
        (fun ω hω => ⟨(h ω hω).1, by have := (h ω hω).2; omega⟩)
      set T' : Ω → ℝ := fun ω => T ω * B.word s M c ω with hT'
      have hinv : ∀ a b ω, T' (B.loc (s + M) a b ω) = T' ω := fun a b ω => by
        simp only [hT']; rw [hT.1, B.word_loc (by omega)]
      have hsupp : ∀ ω, T' ω ≠ 0 → B.kk ω ≤ s + M ∧ s + M + 1 < B.ll ω := fun ω hω => by
        have := h ω (left_ne_zero_of_mul hω); omega
      have e2 : ∑ ω, B.P ω * T ω * B.word s (M + 2) c ω = B.pairW (s + M) T' (c (M + 1)) (c M) := by
        unfold pairW
        refine Finset.sum_congr rfl fun ω _ => ?_
        simp only [hT', word, prod_range_succ, show s + (M + 1) = s + M + 1 by ring]
        ring
      have e1 : ∑ ω, B.P ω * T ω * B.word s (M + 1) c ω = ∑ b, B.pairW (s + M) T' b (c M) := by
        unfold pairW
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases hT0 : T' ω = 0
        · have : T ω * B.word s (M + 1) c ω = 0 := by
            rw [word, prod_range_succ, ← mul_assoc]
            change T' ω * _ = 0
            rw [hT0, zero_mul]
          rw [mul_assoc, this, mul_zero]
          exact (Finset.sum_eq_zero fun b _ => by rw [hT0]; ring).symm
        have hl : s + M + 1 < (B.y ω).length :=
          lt_of_lt_of_le (hsupp ω hT0).2 (B.ll_le ω)
        rw [← Finset.sum_congr rfl fun b _ => by
          rw [show B.P ω * T' ω *
              (lv (ind (c M)) (B.y ω) (s + M) * lv (ind b) (B.y ω) (s + M + 1)) =
            lv (ind b) (B.y ω) (s + M + 1) *
              (B.P ω * T' ω * lv (ind (c M)) (B.y ω) (s + M)) by ring],
          ← Finset.sum_mul, sum_lv_ind _ hl, one_mul]
        simp only [hT', word, prod_range_succ]
        ring
      rw [e2, statW, mul_assoc, ← ih, e1]
      by_cases hc : c (M + 1) = c M
      · rw [if_pos hc, hc, B.pairW_self, zero_mul]
      · rw [if_neg hc, ← B.pairW_eq hinv hsupp hc, rr, ← mul_assoc, inv_mul_cancel₀, one_mul]
        have : (2 : ℝ) ≤ d := by exact_mod_cast hd
        linarith

/-! ### eq:colour-variance -/

/-- The alternating sum of the charges of the colours at the depths `s, …, s + M - 1`. -/
def altSum (q : Fin d → ℝ) (s M : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ range M, (-1 : ℝ) ^ i * lv q (B.y ω) (s + i)

/-- **eq:colour-variance**: `E[𝒥²; T] = χ Σ_{i,i'<M} r^{|i-i'|} E[T]` for the alternating sum
`𝒥` along `M` consecutive depths of the branch, given coarse data `T`. -/
theorem seg_sq_eq (hd : 2 ≤ d) {q : Fin d → ℝ} (hq : ∑ a, q a = 0) {T : Ω → ℝ}
    (hT : B.Coarse T) (s M : ℕ) (hsupp : ∀ ω, T ω ≠ 0 → B.kk ω ≤ s ∧ s + M ≤ B.ll ω) :
    ∑ ω, B.P ω * T ω * B.altSum q s M ω ^ 2 =
      chi q * (∑ i ∈ range M, ∑ i' ∈ range M, rr d ^ (i - i' + (i' - i))) *
        ∑ ω, B.P ω * T ω := by
  have hpair : ∀ i ∈ range M, ∀ i' ∈ range M,
      ∑ ω, B.P ω * T ω * (((-1 : ℝ) ^ i * lv q (B.y ω) (s + i)) *
        ((-1 : ℝ) ^ i' * lv q (B.y ω) (s + i'))) =
      chi q * rr d ^ (i - i' + (i' - i)) * ∑ ω, B.P ω * T ω := by
    intro i hi i' hi'
    simp only [mem_range] at hi hi'
    have key : ∀ j n : ℕ, j + n < M →
        ∑ ω, B.P ω * T ω * (((-1 : ℝ) ^ j * lv q (B.y ω) (s + j)) *
          ((-1 : ℝ) ^ (j + n) * lv q (B.y ω) (s + (j + n)))) =
        chi q * rr d ^ n * ∑ ω, B.P ω * T ω := by
      intro j n hjn
      have hc := B.cov hd hq (s + j) n hT (fun ω hω => by have := hsupp ω hω; omega)
      have e1 : (-1 : ℝ) ^ j * (-1) ^ (j + n) = (-1) ^ n := by
        rw [pow_add, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp
      have e2 : (-1 : ℝ) ^ n * (-rr d) ^ n = rr d ^ n := by rw [← mul_pow]; simp
      calc _ = (-1 : ℝ) ^ n * ∑ ω, B.P ω * T ω *
            (lv q (B.y ω) (s + j) * lv q (B.y ω) (s + j + n)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ω _ => ?_
            rw [← e1, show s + (j + n) = s + j + n by ring]; ring
        _ = _ := by rw [hc, ← mul_assoc, e2]; ring
    rcases le_total i i' with h | h
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [key i n hi', show i - (i + n) + (i + n - i) = n by omega]
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [show i' + n - i' + (i' - (i' + n)) = n by omega, ← key i' n hi]
      exact Finset.sum_congr rfl fun ω _ => by ring
  have hexp : ∀ ω, B.P ω * T ω * B.altSum q s M ω ^ 2 = ∑ i ∈ range M, ∑ i' ∈ range M,
      B.P ω * T ω * (((-1 : ℝ) ^ i * lv q (B.y ω) (s + i)) *
        ((-1 : ℝ) ^ i' * lv q (B.y ω) (s + i'))) := by
    intro ω
    rw [altSum, pow_two, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  calc ∑ ω, B.P ω * T ω * B.altSum q s M ω ^ 2
      = ∑ i ∈ range M, ∑ i' ∈ range M, ∑ ω, B.P ω * T ω *
          (((-1 : ℝ) ^ i * lv q (B.y ω) (s + i)) * ((-1 : ℝ) ^ i' * lv q (B.y ω) (s + i'))) := by
        rw [Finset.sum_congr rfl fun ω _ => hexp ω, Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i ∈ range M, ∑ i' ∈ range M, chi q * rr d ^ (i - i' + (i' - i)) * ∑ ω, B.P ω * T ω :=
        Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun i' hi' => hpair i hi i' hi'
    _ = (∑ i ∈ range M, ∑ i' ∈ range M, rr d ^ (i - i' + (i' - i))) *
          (chi q * ∑ ω, B.P ω * T ω) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i' _ => by ring
    _ = _ := by ring

end Branch

/-! ### The sum `Σ_{i,i'<M} r^{|i-i'|}` -/

theorem sum_pow_dist_succ (r : ℝ) (M : ℕ) :
    ∑ i ∈ range (M + 1), ∑ i' ∈ range (M + 1), r ^ (i - i' + (i' - i)) =
      ∑ i ∈ range M, ∑ i' ∈ range M, r ^ (i - i' + (i' - i)) + 1 +
        2 * ∑ h ∈ Ico 1 (M + 1), r ^ h := by
  have e1 : ∀ i ∈ range M, r ^ (i - M + (M - i)) = r ^ (M - 1 - i + 1) := fun i hi => by
    simp only [mem_range] at hi; congr 1; omega
  have e2 : ∀ i ∈ range M, r ^ (M - i + (i - M)) = r ^ (M - 1 - i + 1) := fun i hi => by
    simp only [mem_range] at hi; congr 1; omega
  have e3 : ∑ i ∈ range M, r ^ (M - 1 - i + 1) = ∑ h ∈ Ico 1 (M + 1), r ^ h := by
    rw [Finset.sum_range_reflect (fun j => r ^ (j + 1)) M, Finset.sum_Ico_eq_sum_range,
      show M + 1 - 1 = M by omega]
    exact Finset.sum_congr rfl fun j _ => by rw [add_comm]
  rw [Finset.sum_range_succ, Finset.sum_range_succ (fun i' => r ^ (M - i' + (i' - M))),
    Finset.sum_congr rfl fun i _ => Finset.sum_range_succ (fun i' => r ^ (i - i' + (i' - i))) M,
    Finset.sum_add_distrib, Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, e3]
  simp only [Nat.sub_self, add_zero, pow_zero]
  ring

/-- `Σ_{i,i'<M} r^{|i-i'|} = M + 2Σ_{h=1}^{M-1}(M-h)r^h`. -/
theorem sum_pow_dist_eq (r : ℝ) (M : ℕ) :
    ∑ i ∈ range M, ∑ i' ∈ range M, r ^ (i - i' + (i' - i)) =
      M + 2 * ∑ h ∈ Ico 1 M, ((M : ℝ) - h) * r ^ h := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_pow_dist_succ, ih]
    have e : ∑ h ∈ Ico 1 (M + 1), (((M + 1 : ℕ) : ℝ) - h) * r ^ h =
        ∑ h ∈ Ico 1 M, ((M : ℝ) - h) * r ^ h + ∑ h ∈ Ico 1 (M + 1), r ^ h := by
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · simp
      have e4 : ∑ h ∈ Ico 1 (M + 1), (((M + 1 : ℕ) : ℝ) - h) * r ^ h =
          ∑ h ∈ Ico 1 (M + 1), (((M : ℝ) - h) * r ^ h + r ^ h) :=
        Finset.sum_congr rfl fun h _ => by push_cast; ring
      rw [e4, Finset.sum_add_distrib,
        Finset.sum_Ico_succ_top (show 1 ≤ M by omega) (fun h => ((M : ℝ) - h) * r ^ h)]
      simp
    rw [e]; push_cast; ring

theorem le_sum_pow_dist {r : ℝ} (hr : 0 ≤ r) (M : ℕ) :
    (M : ℝ) ≤ ∑ i ∈ range M, ∑ i' ∈ range M, r ^ (i - i' + (i' - i)) := by
  rw [sum_pow_dist_eq]
  have : 0 ≤ ∑ h ∈ Ico 1 M, ((M : ℝ) - h) * r ^ h := Finset.sum_nonneg fun h hh => by
    simp only [mem_Ico] at hh
    exact mul_nonneg (by have : (h : ℝ) < M := by exact_mod_cast hh.2
                         linarith) (pow_nonneg hr h)
  linarith

theorem sum_pow_dist_le {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    ∑ i ∈ range M, ∑ i' ∈ range M, r ^ (i - i' + (i' - i)) ≤ M * ((1 + r) / (1 - r)) := by
  rw [sum_pow_dist_eq]
  have h1 : ∑ h ∈ Ico 1 M, ((M : ℝ) - h) * r ^ h ≤ M * ∑ h ∈ Ico 1 M, r ^ h := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h hh => mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr h)
    have : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    linarith
  have h2 : ∑ h ∈ Ico 1 M, r ^ h ≤ r ^ 1 / (1 - r) := geom_sum_Ico_le_of_lt_one hr hr1
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have h3 : (M : ℝ) * ∑ h ∈ Ico 1 M, r ^ h ≤ M * (r / (1 - r)) := by
    rw [pow_one] at h2; exact mul_le_mul_of_nonneg_left h2 hM
  have e : (M : ℝ) * ((1 + r) / (1 - r)) = M + 2 * (M * (r / (1 - r))) := by
    have : 1 - r ≠ 0 := by linarith
    field_simp; ring
  rw [e]; linarith

/-- `(1 + r)/(1 - r) = 1/v` for `r = 1/(d-1)`. -/
theorem one_add_rr_div (hd : 3 ≤ d) : (1 + rr d) / (1 - rr d) = 1 / vel d := by
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (d : ℝ) - 2 ≠ 0 := by linarith
  have h0 : (d : ℝ) ≠ 0 := by linarith
  have e1 : 1 + ((d : ℝ) - 1)⁻¹ = d / (d - 1) := by field_simp; ring
  have e2 : 1 - ((d : ℝ) - 1)⁻¹ = (d - 2) / (d - 1) := by field_simp; ring
  have e3 : 1 - 2 / (d : ℝ) = (d - 2) / d := by field_simp
  rw [Branch.rr, vel, e1, e2, e3]
  field_simp

namespace Branch

variable {Ω : Type*} [Fintype Ω] (B : Branch d Ω)

/-- **eq:colour-variance, bounds**: `χM E[T] ≤ E[𝒥²; T] ≤ χM/v E[T]`. -/
theorem seg_sq_bounds (hd : 3 ≤ d) {q : Fin d → ℝ} (hq : ∑ a, q a = 0) {T : Ω → ℝ}
    (hT : B.Coarse T) (hT0 : ∀ ω, 0 ≤ T ω) (s M : ℕ)
    (hsupp : ∀ ω, T ω ≠ 0 → B.kk ω ≤ s ∧ s + M ≤ B.ll ω) :
    chi q * M * ∑ ω, B.P ω * T ω ≤ ∑ ω, B.P ω * T ω * B.altSum q s M ω ^ 2 ∧
      ∑ ω, B.P ω * T ω * B.altSum q s M ω ^ 2 ≤ chi q * M / vel d * ∑ ω, B.P ω * T ω := by
  have hr0 := rr_nonneg (show 2 ≤ d by omega)
  have hr1 : rr d < 1 := lt_of_le_of_lt (Branch.rr_le_half hd) (by norm_num)
  have hP : 0 ≤ ∑ ω, B.P ω * T ω := Finset.sum_nonneg fun ω _ => mul_nonneg (B.P_nonneg ω) (hT0 ω)
  have hχ := chi_nonneg q
  rw [B.seg_sq_eq (by omega) hq hT s M hsupp]
  constructor
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_sum_pow_dist hr0 M) hχ) hP
  · refine mul_le_mul_of_nonneg_right ?_ hP
    rw [mul_div_assoc, ← mul_one_div (M : ℝ), ← one_add_rr_div hd]
    exact mul_le_mul_of_nonneg_left (sum_pow_dist_le hr0 hr1 M) hχ

end Branch

end Kpz.Singlet
