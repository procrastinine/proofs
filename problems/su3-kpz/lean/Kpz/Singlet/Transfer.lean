import Kpz.Singlet.Main
import Kpz.Singlet.Fourth

/-! The law of the transferred charge in finite volume (thm:singlet-transfer).

In the two-measurement protocol on the Temperley--Lieb chain of `2n` sites the configuration is
measured, evolved for the time `t` and measured again; the pair `(w, w')` has the weight
`|⟨w| e^{-itH} |w'⟩|² / d^{2n}`, and the transferred charge is `𝒥 = F(x_n(w')) - F(x_n(w))`.
For `n = ⌈A (1 + |t|)⌉` this file proves that `𝒥` lives on the scale `√χ |t|^{1/4}`:
two-sided bounds for the moments of order `1`, `2` and `4`, and a lower bound for the
probability that `𝒥²` is of order `χ √|t|`.

The fourth moment is bounded as the second moment in `Kpz.Singlet.Upper`: on the support of the
two-measurement law the conserved function `D` of the endpoint of the walk takes the same value
on both configurations, so `𝒥` is the difference of the values of `F(x_n) - D` at two uniformly
distributed configurations, and `F(x_n) - D` is a sum of two alternating sums along segments of
branches, to which `Kpz.Singlet.Branch.seg_four_le` applies. The moments of order `s ∉ {1, 2, 4}`
of thm:singlet-transfer are not treated. -/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.Frobenius

namespace Kpz.Singlet

open Branch (rr rr_nonneg rr_le_half chi chi_nonneg)

variable {d L : ℕ}

/-! ### The second moment of the dip of the walk -/

theorem sum_odd_range (m : ℕ) : ∑ i ∈ range m, (2 * ((1 + i : ℕ) : ℝ) - 1) = (m : ℝ) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem sum_odd_geom (n : ℕ) :
    ∑ i ∈ range n, (2 * ((1 + i : ℕ) : ℝ) - 1) * (1 / 2 : ℝ) ^ (1 + i) =
      3 - (2 * n + 3) * (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- The mean square of the dip of the walk after time `n` is at most `3`. -/
theorem avg_dip_sq (hd : 3 ≤ d) {n k : ℕ} (h : n + k ≤ L) :
    avg (fun w : Config d L => ((dep w n - minDepth w n k : ℕ) : ℝ) ^ 2) ≤ 3 := by
  have hr0 := rr_nonneg (show 2 ≤ d by omega)
  have hr1 := rr_le_half hd
  have hpt : ∀ w : Config d L, ((dep w n - minDepth w n k : ℕ) : ℝ) ^ 2 ≤
      ∑ j ∈ Ico 1 (n + 1), (2 * (j : ℝ) - 1) *
        (if minDepth w n k + j ≤ dep w n then (1 : ℝ) else 0) := by
    intro w
    have hmn : dep w n - minDepth w n k ≤ n := by have := dep_le w n; omega
    have hsub : Ico 1 (dep w n - minDepth w n k + 1) ⊆ Ico 1 (n + 1) :=
      Finset.Ico_subset_Ico le_rfl (by omega)
    have e : ((dep w n - minDepth w n k : ℕ) : ℝ) ^ 2 =
        ∑ j ∈ Ico 1 (dep w n - minDepth w n k + 1), (2 * (j : ℝ) - 1) *
          (if minDepth w n k + j ≤ dep w n then (1 : ℝ) else 0) := by
      rw [← sum_odd_range, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.1 hi
      rw [ite_eq_left (show minDepth w n k + (1 + i) ≤ dep w n by omega), mul_one]
    rw [e]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => ?_
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Ico.1 hj).1
    refine mul_nonneg (by linarith) ?_
    split_ifs <;> norm_num
  refine le_trans (avg_mono hpt) ?_
  rw [avg_sum]
  have h1 : ∀ j ∈ Ico 1 (n + 1), avg (fun w : Config d L => (2 * (j : ℝ) - 1) *
      (if minDepth w n k + j ≤ dep w n then (1 : ℝ) else 0)) ≤
      (2 * (j : ℝ) - 1) * (1 / 2 : ℝ) ^ j := by
    intro j hj
    have hj1 := (Finset.mem_Ico.1 hj).1
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    rw [avg_mul_left]
    exact mul_le_mul_of_nonneg_left
      ((avg_dip_tail hd h hj1).trans (pow_le_pow_left₀ hr0 hr1 j)) (by linarith)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, sum_odd_geom]
  have : 0 ≤ (2 * (n : ℝ) + 3) * (1 / 2 : ℝ) ^ n := by positivity
  linarith

/-! ### The fourth moment of the distance to the conserved quantity -/

theorem sq_sum_four_le (p q r s : ℝ) :
    (p + q + r + s) ^ 2 ≤ 4 * (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) := by
  nlinarith [sq_nonneg (p - q), sq_nonneg (p - r), sq_nonneg (p - s), sq_nonneg (q - r),
    sq_nonneg (q - s), sq_nonneg (r - s)]

/-- The difference of `F(x_n)` and the conserved function `F(z)` of the vertex `z` at half depth
of the endpoint of the walk of `2n` steps. -/
def gap (q : Fin d → ℝ) (n : ℕ) (w : Config d L) : ℝ :=
  altSum q (stk w n) - altSum q ((stk w (n + n)).take ((stk w (n + n)).length / 2))

theorem avg_gap_four (hd : 3 ≤ d) {q : Fin d → ℝ} (hq : ∑ a, q a = 0) (n : ℕ) :
    avg (fun w : Config d (2 * n) => gap q n w ^ 4) ≤
      44864 * (∑ a, q a ^ 2) ^ 2 * (16 + 24 * n) := by
  have hd0 : 0 < d := by omega
  have hd2 : 2 ≤ d := by omega
  set B₁ := walkBranch d (2 * n) n with hB₁
  set B₂ := walkBranch d (2 * n) (n + n) with hB₂
  set S₁ : Config d (2 * n) → ℝ :=
    B₁.seg (fun w => minDepth w n n) (fun w => dep w n) (n + n) q with hS₁
  set S₂ : Config d (2 * n) → ℝ :=
    B₂.seg (fun w => min (minDepth w n n) (dep w (n + n) / 2))
      (fun w => max (minDepth w n n) (dep w (n + n) / 2)) (n + n) q with hS₂
  have h3 : avg (fun w : Config d (2 * n) => gap q n w ^ 4) ≤
      8 * avg (fun w => S₁ w ^ 4) + 8 * avg (fun w => S₂ w ^ 4) := by
    rw [← avg_mul_left, ← avg_mul_left, ← avg_add]
    refine avg_mono fun w => ?_
    have h' : gap q n w ^ 2 ≤ 2 * S₁ w ^ 2 + 2 * S₂ w ^ 2 :=
      upper_decomp q w n n (K := n + n) le_rfl
    have h4 : gap q n w ^ 4 ≤ (2 * S₁ w ^ 2 + 2 * S₂ w ^ 2) ^ 2 := by
      rw [show gap q n w ^ 4 = (gap q n w ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (sq_nonneg _) h' 2
    nlinarith [sq_nonneg (S₁ w ^ 2 - S₂ w ^ 2)]
  -- first segment
  have h4 : avg (fun w => S₁ w ^ 4) ≤ 5608 * (∑ a, q a ^ 2) ^ 2 * 3 := by
    have hc₀ : B₁.Coarse (fun w : Config d (2 * n) => minDepth w n n) :=
      walkBranch_coarse n fun w w' h => minDepth_congr h n n
    have hc₁ : B₁.Coarse (fun w : Config d (2 * n) => dep w n) :=
      walkBranch_coarse n fun w w' h => congrFun h n
    have := B₁.seg_four_le hd hq hc₀.1 hc₁.1 (fun _ => Nat.zero_le _) (fun _ => le_rfl) (n + n)
    rw [walkBranch_sum, walkBranch_sum] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hlen : (fun w : Config d (2 * n) =>
        Branch.len (fun w : Config d (2 * n) => minDepth w n n) (fun w => dep w n) (n + n) w ^ 2) =
          fun w => ((dep w n - minDepth w n n : ℕ) : ℝ) ^ 2 := funext fun w => by
      rw [Branch.len_eq (fun w : Config d (2 * n) => minDepth w n n) (fun w => dep w n) (ω := w)
        ((dep_le w n).trans (by omega))]
    rw [hlen]
    exact avg_dip_sq hd (by omega)
  -- second segment
  have h5 : avg (fun w => S₂ w ^ 4) ≤ 5608 * (∑ a, q a ^ 2) ^ 2 * (13 + 24 * n) := by
    have hc₀ : B₂.Coarse (fun w : Config d (2 * n) => min (minDepth w n n) (dep w (n + n) / 2)) :=
      walkBranch_coarse (n + n) fun w w' h => by
        show min (minDepth w n n) (dep w (n + n) / 2) = min (minDepth w' n n) (dep w' (n + n) / 2)
        rw [minDepth_congr h, congrFun h]
    have hc₁ : B₂.Coarse (fun w : Config d (2 * n) => max (minDepth w n n) (dep w (n + n) / 2)) :=
      walkBranch_coarse (n + n) fun w w' h => by
        show max (minDepth w n n) (dep w (n + n) / 2) = max (minDepth w' n n) (dep w' (n + n) / 2)
        rw [minDepth_congr h, congrFun h]
    have := B₂.seg_four_le hd hq hc₀.1 hc₁.1 (fun _ => Nat.zero_le _)
      (fun w => max_le (minDepth_le w n le_rfl) (Nat.div_le_self _ _)) (n + n)
    rw [walkBranch_sum, walkBranch_sum] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hlen : ∀ w : Config d (2 * n),
        Branch.len (fun w : Config d (2 * n) => min (minDepth w n n) (dep w (n + n) / 2))
          (fun w => max (minDepth w n n) (dep w (n + n) / 2)) (n + n) w ^ 2 ≤
          4 * ((dep w n - minDepth w n n : ℕ) : ℝ) ^ 2 +
            (4 * ((dep w n : ℝ) - vel d * n) ^ 2 +
              (((dep w (n + n) : ℝ) - vel d * (n + n : ℕ)) ^ 2 + 1)) := by
      intro w
      rw [Branch.len_eq (fun w : Config d (2 * n) => min (minDepth w n n) (dep w (n + n) / 2))
        (fun w => max (minDepth w n n) (dep w (n + n) / 2)) (ω := w)
        (show max (minDepth w n n) (dep w (n + n) / 2) ≤ n + n from
          max_le ((minDepth_le w n le_rfl).trans (dep_le w _))
            ((Nat.div_le_self _ _).trans (dep_le w _))), nat_max_sub_min,
        Nat.cast_sub (minDepth_le_dep w n n)]
      have hμ : (minDepth w n n : ℝ) ≤ dep w n := by exact_mod_cast minDepth_le_dep w n n
      have hm1 : (2 : ℝ) * (dep w (n + n) / 2 : ℕ) ≤ dep w (n + n) := by
        exact_mod_cast Nat.mul_div_le (dep w (n + n)) 2
      have hm2 : (dep w (n + n) : ℝ) ≤ 2 * (dep w (n + n) / 2 : ℕ) + 1 := by
        have : dep w (n + n) ≤ 2 * (dep w (n + n) / 2) + 1 := by omega
        exact_mod_cast this
      have b1 := le_abs_self ((dep w n : ℝ) - vel d * n)
      have b2 := neg_abs_le ((dep w n : ℝ) - vel d * n)
      have b3 := le_abs_self ((dep w (n + n) : ℝ) - vel d * (n + n : ℕ))
      have b4 := neg_abs_le ((dep w (n + n) : ℝ) - vel d * (n + n : ℕ))
      have hx : |(minDepth w n n : ℝ) - (dep w (n + n) / 2 : ℕ)| ≤
          ((dep w n : ℝ) - minDepth w n n) + |(dep w n : ℝ) - vel d * n| +
            |(dep w (n + n) : ℝ) - vel d * (n + n : ℕ)| / 2 + 1 / 2 := by
        push_cast at b3 b4 ⊢
        rw [abs_le]
        constructor <;> linarith
      have h6 := pow_le_pow_left₀ (abs_nonneg _) hx 2
      have h7 := sq_sum_four_le ((dep w n : ℝ) - minDepth w n n) |(dep w n : ℝ) - vel d * n|
        (|(dep w (n + n) : ℝ) - vel d * (n + n : ℕ)| / 2) (1 / 2)
      rw [div_pow, sq_abs, sq_abs] at h7
      linarith
    refine (avg_mono hlen).trans ?_
    rw [avg_add, avg_add, avg_add, avg_mul_left, avg_mul_left, avg_const hd0]
    have m1 := avg_dip_sq (d := d) (L := 2 * n) hd (show n + n ≤ 2 * n by omega)
    have m2 := avg_dep_sq (d := d) (L := 2 * n) hd2 (show n ≤ 2 * n by omega)
    have m3 := avg_dep_sq (d := d) (L := 2 * n) hd2 (show n + n ≤ 2 * n by omega)
    push_cast at m3 ⊢
    linarith
  calc avg (fun w : Config d (2 * n) => gap q n w ^ 4)
      ≤ 8 * avg (fun w => S₁ w ^ 4) + 8 * avg (fun w => S₂ w ^ 4) := h3
    _ ≤ 8 * (5608 * (∑ a, q a ^ 2) ^ 2 * 3) + 8 * (5608 * (∑ a, q a ^ 2) ^ 2 * (13 + 24 * n)) := by
        linarith
    _ = 44864 * (∑ a, q a ^ 2) ^ 2 * (16 + 24 * n) := by ring

/-! ### The two-measurement law -/

/-- The two-measurement law is carried by the pairs of configurations with equal values of a
conserved diagonal operator. -/
theorem tw_eq_zero_of_commute {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    {D : ι → ℂ} (hc : Commute H (diagonal D)) (t : ℝ) {w w' : ι} (h : D w ≠ D w') :
    tw H t w w' = 0 := by
  have h1 := congrFun (congrFun (commute_expI hc t).eq w) w'
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h1
  have h2 : expI H t w w' = 0 := by
    have h3 : expI H t w w' * (D w' - D w) = 0 := by rw [mul_sub, h1]; ring
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact h4
    · exact absurd (sub_eq_zero.1 h4).symm h
  unfold tw
  rw [h2]
  simp

theorem pairAvg_congr_of_commute {D : Config d L → ℂ} (hc : Commute (tlH d L) (diagonal D))
    (t : ℝ) {f g : Config d L → Config d L → ℝ} (h : ∀ w w', D w = D w' → f w w' = g w w') :
    pairAvg t f = pairAvg t g := by
  unfold pairAvg
  congr 1
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
  by_cases hD : D w = D w'
  · rw [h w w' hD]
  · rw [tw_eq_zero_of_commute hc t hD, zero_mul, zero_mul]

/-- The charge transferred across the middle of the chain between the two measurements,
`𝒥 = F(x_n(w')) - F(x_n(w))` (thm:singlet-transfer). -/
def xfer (q : Fin d → ℝ) (n : ℕ) (w w' : Config d L) : ℝ :=
  altSum q (stk w' n) - altSum q (stk w n)

/-- The fourth moment of the transferred charge on the chain of `2n` sites, at all times. -/
theorem pairAvg_xfer_four (hd : 3 ≤ d) {q : Fin d → ℝ} (hq : ∑ a, q a = 0) (n : ℕ) (t : ℝ) :
    pairAvg (d := d) (L := 2 * n) t (fun w w' => xfer q n w w' ^ 4) ≤
      16 * (44864 * (∑ a, q a ^ 2) ^ 2 * (16 + 24 * n)) := by
  have hcomm := tlH_commute_diagonal_last (d := d) (L := 2 * n)
    (fun y => ((altSum q (y.take (y.length / 2)) : ℝ) : ℂ)) (show 2 * n ≤ n + n by omega)
  have h1 : pairAvg (d := d) (L := 2 * n) t (fun w w' => xfer q n w w' ^ 4) =
      pairAvg (d := d) (L := 2 * n) t (fun w w' => (gap q n w' - gap q n w) ^ 4) :=
    pairAvg_congr_of_commute hcomm t fun w w' hD => by
      have hD' : altSum q ((stk w (n + n)).take ((stk w (n + n)).length / 2)) =
          altSum q ((stk w' (n + n)).take ((stk w' (n + n)).length / 2)) :=
        Complex.ofReal_injective hD
      unfold xfer gap
      rw [hD']
      ring
  rw [h1]
  refine (pairAvg_mono t fun w w' => sub_pow_four_le (gap q n w') (gap q n w)).trans ?_
  rw [pairAvg_mul_left, pairAvg_add, pairAvg_snd, pairAvg_fst]
  have := avg_gap_four hd hq n
  linarith

/-! ### From the moments to the law -/

theorem pairAvg_const (hd : 0 < d) (t : ℝ) (c : ℝ) :
    pairAvg (d := d) (L := L) t (fun _ _ => c) = c := by
  rw [pairAvg_fst t (fun _ => c), avg_const hd]

theorem pairAvg_nonneg (hd : 0 < d) (t : ℝ) {f : Config d L → Config d L → ℝ}
    (h : ∀ w w', 0 ≤ f w w') : 0 ≤ pairAvg t f := by
  have := pairAvg_mono t (f := fun _ _ => 0) (g := f) h
  rwa [pairAvg_const hd] at this

theorem two_mul_pairAvg_sq_le (hd : 0 < d) (t : ℝ) (g : Config d L → Config d L → ℝ) (μ : ℝ) :
    2 * μ * pairAvg t (fun w w' => g w w' ^ 2) ≤ pairAvg t (fun w w' => g w w' ^ 4) + μ ^ 2 := by
  have h : pairAvg t (fun w w' => 2 * μ * g w w' ^ 2) ≤
      pairAvg t (fun w w' => g w w' ^ 4 + μ ^ 2) :=
    pairAvg_mono t fun w w' => by nlinarith [sq_nonneg (g w w' ^ 2 - μ)]
  rwa [pairAvg_mul_left, pairAvg_add, pairAvg_const hd] at h

theorem pairAvg_abs_sq_le (hd : 0 < d) (t : ℝ) (g : Config d L → Config d L → ℝ) :
    pairAvg t (fun w w' => |g w w'|) ^ 2 ≤ pairAvg t (fun w w' => g w w' ^ 2) := by
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = pairAvg t (fun w w' => |g w w'|) := ⟨_, rfl⟩
  have h : pairAvg t (fun w w' => 2 * ν * |g w w'|) ≤
      pairAvg t (fun w w' => g w w' ^ 2 + ν ^ 2) :=
    pairAvg_mono t fun w w' => by nlinarith [sq_nonneg (|g w w'| - ν), sq_abs (g w w')]
  rw [pairAvg_mul_left, pairAvg_add, pairAvg_const hd, ← hν] at h
  rw [← hν]
  nlinarith

/-- A Paley--Zygmund and Markov estimate in one inequality: the second moment is controlled by
the fourth moment and the probability of a window. -/
theorem pairAvg_window (hd : 0 < d) (t : ℝ) (g : Config d L → Config d L → ℝ) {a lam Lam : ℝ}
    (ha : 0 ≤ a) (hlam : 0 < lam) (hLam : 0 < Lam) :
    pairAvg t (fun w w' => g w w' ^ 2) ≤
      a / 2 + (1 / (2 * lam) * pairAvg t (fun w w' => g w w' ^ 4) +
        (lam / 2 * pairAvg t (fun w w' =>
            if a / 2 ≤ g w w' ^ 2 ∧ g w w' ^ 2 ≤ Lam then (1 : ℝ) else 0) +
          lam / (2 * Lam) * pairAvg t (fun w w' => g w w' ^ 2))) := by
  have h : pairAvg t (fun w w' => g w w' ^ 2) ≤
      pairAvg t (fun w w' => a / 2 + (1 / (2 * lam) * g w w' ^ 4 +
        (lam / 2 * (if a / 2 ≤ g w w' ^ 2 ∧ g w w' ^ 2 ≤ Lam then (1 : ℝ) else 0) +
          lam / (2 * Lam) * g w w' ^ 2))) := by
    refine pairAvg_mono t fun w w' => ?_
    have hY : 0 ≤ g w w' ^ 2 := sq_nonneg _
    have h4 : g w w' ^ 4 = (g w w' ^ 2) ^ 2 := by ring
    rw [h4]
    generalize g w w' ^ 2 = Y at hY
    have key : Y ≤ 1 / (2 * lam) * Y ^ 2 + lam / 2 := by
      have e : 1 / (2 * lam) * Y ^ 2 + lam / 2 - Y = (Y - lam) ^ 2 / (2 * lam) := by
        field_simp; ring
      have : 0 ≤ (Y - lam) ^ 2 / (2 * lam) := by positivity
      linarith
    have hpos1 : 0 ≤ 1 / (2 * lam) * Y ^ 2 := by positivity
    have hpos2 : 0 ≤ lam / (2 * Lam) * Y := by positivity
    by_cases h1 : a / 2 ≤ Y
    · by_cases h2 : Y ≤ Lam
      · rw [ite_eq_left (show a / 2 ≤ Y ∧ Y ≤ Lam from ⟨h1, h2⟩)]
        linarith
      · rw [ite_eq_right (show ¬(a / 2 ≤ Y ∧ Y ≤ Lam) from fun h => h2 h.2)]
        have : lam / 2 ≤ lam / (2 * Lam) * Y := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left (le_of_lt (not_le.1 h2)) hlam.le]
        linarith
    · rw [ite_eq_right (show ¬(a / 2 ≤ Y ∧ Y ≤ Lam) from fun h => h1 h.1)]
      linarith [not_le.1 h1]
  rwa [pairAvg_add, pairAvg_const hd, pairAvg_add, pairAvg_mul_left, pairAvg_add,
    pairAvg_mul_left, pairAvg_mul_left] at h

/-- Two-sided bounds for the second moment on the scale `u` and an upper bound for the fourth
moment on the scale `u²` give the law of `g²` on the scale `u`. -/
theorem transfer_of_moments (hd : 0 < d) (t : ℝ) (g : Config d L → Config d L → ℝ)
    {c₂ C₂ K u : ℝ} (hc : 0 < c₂) (hC : 0 < C₂) (hK : 0 < K) (hu : 0 ≤ u)
    (h2l : c₂ * u ≤ pairAvg t (fun w w' => g w w' ^ 2))
    (h2u : pairAvg t (fun w w' => g w w' ^ 2) ≤ 2 * C₂ * u)
    (h4u : pairAvg t (fun w w' => g w w' ^ 4) ≤ K * u ^ 2) :
    (c₂ / 2 * u ≤ pairAvg t (fun w w' => g w w' ^ 2) ∧
      pairAvg t (fun w w' => g w w' ^ 2) ≤ (2 * C₂ / (c₂ ^ 2 / (8 * K)) + K + 2 * C₂) * u) ∧
    ((c₂ / 2 * u) ^ 2 ≤ pairAvg t (fun w w' => g w w' ^ 4) ∧
      pairAvg t (fun w w' => g w w' ^ 4) ≤ (2 * C₂ / (c₂ ^ 2 / (8 * K)) + K + 2 * C₂) * u ^ 2) ∧
    (c₂ ^ 2 / (8 * K) * √(c₂ / 2 * u) ≤ pairAvg t (fun w w' => |g w w'|) ∧
      pairAvg t (fun w w' => |g w w'|) ≤ √((2 * C₂ / (c₂ ^ 2 / (8 * K)) + K + 2 * C₂) * u)) ∧
    (0 < u → c₂ ^ 2 / (8 * K) ≤ pairAvg t (fun w w' =>
      if c₂ / 2 * u ≤ g w w' ^ 2 ∧
        g w w' ^ 2 ≤ (2 * C₂ / (c₂ ^ 2 / (8 * K)) + K + 2 * C₂) * u then (1 : ℝ) else 0)) := by
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = c₂ ^ 2 / (8 * K) := ⟨_, rfl⟩
  rw [← hδ]
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = 2 * C₂ / δ + K + 2 * C₂ := ⟨_, rfl⟩
  rw [← hCdef]
  have hq0 : 0 ≤ 2 * C₂ / δ := by positivity
  have hCpos : 0 < C := by rw [hCdef]; positivity
  have hKC : K ≤ C := by rw [hCdef]; linarith
  have hC2C : 2 * C₂ ≤ C := by rw [hCdef]; linarith
  have hδC : 2 * C₂ ≤ δ * C := by
    have e : δ * (2 * C₂ / δ) = 2 * C₂ := by field_simp
    rw [hCdef, mul_add, mul_add, e]
    nlinarith [mul_pos hδ0 hK, mul_pos hδ0 hC]
  obtain ⟨m₂, hm₂⟩ : ∃ m₂ : ℝ, m₂ = pairAvg t (fun w w' => g w w' ^ 2) := ⟨_, rfl⟩
  obtain ⟨m₄, hm₄⟩ : ∃ m₄ : ℝ, m₄ = pairAvg t (fun w w' => g w w' ^ 4) := ⟨_, rfl⟩
  rw [← hm₂] at h2l h2u ⊢
  rw [← hm₄] at h4u ⊢
  have hcu : 0 ≤ c₂ * u := mul_nonneg hc.le hu
  have h4l : (c₂ * u) ^ 2 ≤ m₄ := by
    have h := two_mul_pairAvg_sq_le hd t g (c₂ * u)
    rw [← hm₂, ← hm₄] at h
    have h' : 2 * (c₂ * u) * (c₂ * u) ≤ 2 * (c₂ * u) * m₂ :=
      mul_le_mul_of_nonneg_left h2l (by positivity)
    nlinarith
  have hprob : 0 < u → δ ≤ pairAvg t (fun w w' =>
      if c₂ / 2 * u ≤ g w w' ^ 2 ∧ g w w' ^ 2 ≤ C * u then (1 : ℝ) else 0) := by
    intro hupos
    obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = 2 * K / c₂ * u := ⟨_, rfl⟩
    have hlam0 : 0 < lam := by rw [hlam]; positivity
    have hw := pairAvg_window hd t g (a := c₂ * u) (lam := lam) (Lam := C * u) hcu hlam0
      (mul_pos hCpos hupos)
    rw [show c₂ * u / 2 = c₂ / 2 * u by ring, ← hm₂, ← hm₄] at hw
    obtain ⟨P, hP⟩ : ∃ P : ℝ, P = pairAvg t (fun w w' =>
      if c₂ / 2 * u ≤ g w w' ^ 2 ∧ g w w' ^ 2 ≤ C * u then (1 : ℝ) else 0) := ⟨_, rfl⟩
    rw [← hP] at hw ⊢
    have hc0 : c₂ ≠ 0 := hc.ne'
    have hK0 : K ≠ 0 := hK.ne'
    have hu0 : u ≠ 0 := hupos.ne'
    have hC0 : C ≠ 0 := hCpos.ne'
    have h_a : 1 / (2 * lam) * m₄ ≤ c₂ * u / 4 := by
      calc 1 / (2 * lam) * m₄ ≤ 1 / (2 * lam) * (K * u ^ 2) :=
            mul_le_mul_of_nonneg_left h4u (by positivity)
        _ = c₂ * u / 4 := by rw [hlam]; field_simp; ring
    have h_b : lam / (2 * (C * u)) * m₂ ≤ lam * (δ / 2) := by
      calc lam / (2 * (C * u)) * m₂ ≤ lam / (2 * (C * u)) * (2 * C₂ * u) :=
            mul_le_mul_of_nonneg_left h2u (by positivity)
        _ = lam * (C₂ / C) := by field_simp
        _ ≤ lam * (δ / 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hlam0.le
            rw [div_le_iff₀ hCpos]
            linarith
    have h_c : c₂ * u / 4 = lam * δ := by rw [hlam, hδ]; field_simp; ring
    have h_d : lam * δ ≤ lam * P := by linarith
    exact le_of_mul_le_mul_left h_d hlam0
  have h1u : pairAvg t (fun w w' => |g w w'|) ≤ √(C * u) := by
    have h := pairAvg_abs_sq_le hd t g
    rw [← hm₂] at h
    have h' : pairAvg t (fun w w' => |g w w'|) ^ 2 ≤ C * u :=
      h.trans (h2u.trans (mul_le_mul_of_nonneg_right hC2C hu))
    exact (le_abs_self _).trans (Real.abs_le_sqrt h')
  have h1l : δ * √(c₂ / 2 * u) ≤ pairAvg t (fun w w' => |g w w'|) := by
    rcases hu.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, Real.sqrt_zero, mul_zero]
      exact pairAvg_nonneg hd t fun w w' => abs_nonneg _
    · have hp := hprob h0
      have hpt : pairAvg t (fun w w' => √(c₂ / 2 * u) *
          (if c₂ / 2 * u ≤ g w w' ^ 2 ∧ g w w' ^ 2 ≤ C * u then (1 : ℝ) else 0)) ≤
          pairAvg t (fun w w' => |g w w'|) := by
        refine pairAvg_mono t fun w w' => ?_
        split_ifs with hB
        · rw [mul_one, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt hB.1
        · rw [mul_zero]
          exact abs_nonneg _
      rw [pairAvg_mul_left] at hpt
      refine le_trans ?_ hpt
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _)
  refine ⟨⟨by linarith, h2u.trans (mul_le_mul_of_nonneg_right hC2C hu)⟩,
    ⟨?_, h4u.trans (mul_le_mul_of_nonneg_right hKC (sq_nonneg u))⟩, ⟨h1l, h1u⟩, hprob⟩
  have h1 : (c₂ / 2 * u) ^ 2 ≤ (c₂ * u) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  linarith

/-! ### thm:singlet-transfer -/

/-- The constant of the fourth moment of the transferred charge. -/
def cK4 (d : ℕ) : ℝ := 717824 * (d : ℝ) ^ 2 * (40 + 9600 * (d : ℝ) ^ 2)

/-- thm:singlet-transfer for the moments of order `1`, `2`, `4` and the probability
bound. On the Temperley--Lieb chain of `2n` sites with `n = ⌈200 d² (1 + |t|)⌉`, under the
two-measurement law at time `t`, the transferred charge `𝒥` satisfies, for `|t| ≥ t₀`,
`E 𝒥² ≍ χ √|t|`, `E 𝒥⁴ ≍ χ² |t|`, `E |𝒥| ≍ √χ |t|^{1/4}`, and
`P(c χ √|t| ≤ 𝒥² ≤ C χ √|t|) ≥ δ`, with constants depending only on `d`. -/
theorem singlet_transfer (hd : 3 ≤ d) :
    ∃ c C δ t₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ 0 < t₀ ∧
      ∀ q : Fin d → ℝ, ∑ a, q a = 0 → ∀ t : ℝ, t₀ ≤ |t| → ∀ n : ℕ,
        n = ⌈200 * (d : ℝ) ^ 2 * (1 + |t|)⌉₊ →
        (c * (chi q * √|t|) ≤ pairAvg (d := d) (L := 2 * n) t (fun w w' => xfer q n w w' ^ 2) ∧
          pairAvg (d := d) (L := 2 * n) t (fun w w' => xfer q n w w' ^ 2) ≤
            C * (chi q * √|t|)) ∧
        ((c * (chi q * √|t|)) ^ 2 ≤
            pairAvg (d := d) (L := 2 * n) t (fun w w' => xfer q n w w' ^ 4) ∧
          pairAvg (d := d) (L := 2 * n) t (fun w w' => xfer q n w w' ^ 4) ≤
            C * (chi q * √|t|) ^ 2) ∧
        (δ * √(c * (chi q * √|t|)) ≤
            pairAvg (d := d) (L := 2 * n) t (fun w w' => |xfer q n w w'|) ∧
          pairAvg (d := d) (L := 2 * n) t (fun w w' => |xfer q n w w'|) ≤
            √(C * (chi q * √|t|))) ∧
        (0 < chi q → δ ≤ pairAvg (d := d) (L := 2 * n) t (fun w w' =>
          if c * (chi q * √|t|) ≤ xfer q n w w' ^ 2 ∧
            xfer q n w w' ^ 2 ≤ C * (chi q * √|t|) then (1 : ℝ) else 0)) := by
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by positivity
  have hc : 0 < c3 d / 8 := by have := c3_pos hd; positivity
  have hC : (0 : ℝ) < 200 * (200 * (d : ℝ) ^ 2 + 3) + 2 := by positivity
  have hK : 0 < cK4 d := by unfold cK4; positivity
  refine ⟨c3 d / 8 / 2, 2 * (200 * (200 * (d : ℝ) ^ 2 + 3) + 2) / ((c3 d / 8) ^ 2 / (8 * cK4 d)) +
    cK4 d + 2 * (200 * (200 * (d : ℝ) ^ 2 + 3) + 2), (c3 d / 8) ^ 2 / (8 * cK4 d), ct0 d,
    by positivity, by positivity, by positivity, ct0_pos d, ?_⟩
  intro q hq t ht n hn
  have hχ := chi_nonneg q
  have ht1 : 1 ≤ |t| := (le_max_left _ _).trans ht
  have hs1 : 1 ≤ √|t| := Real.one_le_sqrt.2 ht1
  have hs2 : √|t| ^ 2 = |t| := Real.sq_sqrt (abs_nonneg t)
  have hA : 200 * (d : ℝ) ^ 2 * (1 + |t|) ≤ n := by rw [hn]; exact Nat.le_ceil _
  have hup : (n : ℝ) ≤ 200 * (d : ℝ) ^ 2 * (1 + |t|) + 1 := by
    rw [hn]; exact (Nat.ceil_lt_add_one (by positivity)).le
  obtain ⟨hle, hge⟩ := (tl_diffusive hd hq).1 t n hA
  have hge := hge ht
  have hu0 : 0 ≤ chi q * √|t| := mul_nonneg hχ (by linarith)
  have hm2 : pairAvg (d := d) (L := 2 * n) t (fun w w' => xfer q n w w' ^ 2) = tlVar q n t := by
    unfold tlVar
    rw [stagCharge_eq_diagonal q (show n ≤ 2 * n by omega), ← pairAvg_sq_sub]
    rfl
  have h2l : c3 d / 8 * (chi q * √|t|) ≤
      pairAvg (d := d) (L := 2 * n) t (fun w w' => xfer q n w w' ^ 2) := by
    rw [hm2, ← mul_assoc]; exact hge
  have hsq : √(1 + |t|) ≤ 2 * √|t| := by
    rw [Real.sqrt_le_iff]
    constructor
    · linarith
    · nlinarith
  have h2u : pairAvg (d := d) (L := 2 * n) t (fun w w' => xfer q n w w' ^ 2) ≤
      2 * (200 * (200 * (d : ℝ) ^ 2 + 3) + 2) * (chi q * √|t|) := by
    rw [hm2]
    calc tlVar q n t ≤ (200 * (200 * (d : ℝ) ^ 2 + 3) + 2) * chi q * √(1 + |t|) := hle
      _ ≤ (200 * (200 * (d : ℝ) ^ 2 + 3) + 2) * chi q * (2 * √|t|) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = _ := by ring
  have h4u : pairAvg (d := d) (L := 2 * n) t (fun w w' => xfer q n w w' ^ 4) ≤
      cK4 d * (chi q * √|t|) ^ 2 := by
    have h := pairAvg_xfer_four hd hq n t
    have hQ : ∑ a, q a ^ 2 = d * chi q := by unfold chi; field_simp
    rw [hQ] at h
    have hn' : (16 : ℝ) + 24 * n ≤ (40 + 9600 * (d : ℝ) ^ 2) * √|t| ^ 2 := by
      rw [hs2]
      nlinarith [mul_nonneg (sq_nonneg (d : ℝ)) (sub_nonneg.2 ht1)]
    calc _ ≤ 16 * (44864 * (d * chi q) ^ 2 * (16 + 24 * n)) := h
      _ ≤ 16 * (44864 * (d * chi q) ^ 2 * ((40 + 9600 * (d : ℝ) ^ 2) * √|t| ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn' (by positivity)) (by norm_num)
      _ = cK4 d * (chi q * √|t|) ^ 2 := by unfold cK4; ring
  obtain ⟨a1, a2, a3, a4⟩ := transfer_of_moments hd0 t
    (fun w w' : Config d (2 * n) => xfer q n w w') hc hC hK hu0 h2l h2u h4u
  exact ⟨a1, a2, a3, fun h => a4 (mul_pos h (by linarith))⟩

/-! ### Moments of every order -/

/-- `pairAvg` as an average over pairs with the weights `p(w, w')`. -/
theorem pairAvg_eq_sum (t : ℝ) (f : Config d L → Config d L → ℝ) :
    pairAvg t f =
      ∑ x : Config d L × Config d L, tw (tlH d L) t x.1 x.2 / (d : ℝ) ^ L * f x.1 x.2 := by
  unfold pairAvg
  rw [Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun w' _ => by ring

/-- Lyapunov's inequality for the two-measurement law: `E|g|^s ≤ (E|g|^r)^{s/r}` for
`0 < s ≤ r`. -/
theorem pairAvg_rpow_le (hd : 0 < d) (t : ℝ) (g : Config d L → Config d L → ℝ) {s r : ℝ}
    (hs : 0 < s) (hsr : s ≤ r) :
    pairAvg t (fun w w' => |g w w'| ^ s) ≤ pairAvg t (fun w w' => |g w w'| ^ r) ^ (s / r) := by
  have hr : 0 < r := lt_of_lt_of_le hs hsr
  have hw : ∀ x ∈ (Finset.univ : Finset (Config d L × Config d L)),
      0 ≤ tw (tlH d L) t x.1 x.2 / (d : ℝ) ^ L := fun x _ => by
    have := tw_nonneg (H := tlH d L) t x.1 x.2; positivity
  have hw1 : ∑ x : Config d L × Config d L, tw (tlH d L) t x.1 x.2 / (d : ℝ) ^ L = 1 := by
    have := pairAvg_const (L := L) hd t 1
    rw [pairAvg_eq_sum] at this
    simpa using this
  have h := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
    (fun x : Config d L × Config d L => tw (tlH d L) t x.1 x.2 / (d : ℝ) ^ L)
    (fun x => |g x.1 x.2| ^ s) hw hw1 (fun x _ => by positivity)
    (show 1 ≤ r / s by rw [le_div_iff₀ hs]; linarith)
  have e : ∀ x : Config d L × Config d L, (|g x.1 x.2| ^ s) ^ (r / s) = |g x.1 x.2| ^ r :=
    fun x => by rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hs.ne']
  simp only [e] at h
  rw [pairAvg_eq_sum, pairAvg_eq_sum]
  set X := ∑ x : Config d L × Config d L, tw (tlH d L) t x.1 x.2 / (d : ℝ) ^ L * |g x.1 x.2| ^ s
  have hX : 0 ≤ X := Finset.sum_nonneg fun x hx => mul_nonneg (hw x hx) (by positivity)
  calc X = (X ^ (r / s)) ^ (s / r) := by
        rw [← Real.rpow_mul hX, div_mul_div_comm, mul_comm r s, div_self (by positivity),
          Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h (by positivity)

/-- **thm:singlet-transfer, every order**: for every `s > 0`,
`E|𝒥|^s ≥ δ (cχ√|t|)^{s/2}`, and for `0 < s ≤ 4`, `E|𝒥|^s ≤ (C(χ√|t|)²)^{s/4}`; both are of the
order `χ^{s/2}|t|^{s/4}`. The lower bound follows from the probability bound of
`singlet_transfer` and the upper bound from its fourth moment by Lyapunov's inequality. -/
theorem singlet_transfer_rpow (hd : 3 ≤ d) :
    ∃ c C δ t₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ 0 < t₀ ∧
      ∀ q : Fin d → ℝ, ∑ a, q a = 0 → ∀ t : ℝ, t₀ ≤ |t| → ∀ n : ℕ,
        n = ⌈200 * (d : ℝ) ^ 2 * (1 + |t|)⌉₊ → ∀ s : ℝ, 0 < s →
        δ * (c * (chi q * √|t|)) ^ (s / 2) ≤
            pairAvg (d := d) (L := 2 * n) t (fun w w' => |xfer q n w w'| ^ s) ∧
          (s ≤ 4 → pairAvg (d := d) (L := 2 * n) t (fun w w' => |xfer q n w w'| ^ s) ≤
            (C * (chi q * √|t|) ^ 2) ^ (s / 4)) := by
  obtain ⟨c, C, δ, t₀, hc, hC, hδ, ht₀, h⟩ := singlet_transfer hd
  refine ⟨c, C, δ, t₀, hc, hC, hδ, ht₀, fun q hq t ht n hn s hs => ?_⟩
  obtain ⟨_, ⟨_, h4⟩, _, hp⟩ := h q hq t ht n hn
  have hd0 : 0 < d := by omega
  have hχ := chi_nonneg q
  set A := c * (chi q * √|t|) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨?_, fun hs4 => ?_⟩
  · rcases (chi_nonneg q).lt_or_eq with hχ0 | hχ0
    · have hδ' := hp hχ0
      calc δ * A ^ (s / 2) ≤ A ^ (s / 2) * pairAvg (d := d) (L := 2 * n) t (fun w w' =>
            if A ≤ xfer q n w w' ^ 2 ∧ xfer q n w w' ^ 2 ≤ C * (chi q * √|t|) then (1 : ℝ)
              else 0) := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left hδ' (by positivity)
        _ = pairAvg (d := d) (L := 2 * n) t (fun w w' => A ^ (s / 2) *
            if A ≤ xfer q n w w' ^ 2 ∧ xfer q n w w' ^ 2 ≤ C * (chi q * √|t|) then (1 : ℝ)
              else 0) := (pairAvg_mul_left t _ _).symm
        _ ≤ _ := pairAvg_mono t fun w w' => by
            split_ifs with hw
            · rw [mul_one]
              have h1 := Real.rpow_le_rpow hA0 hw.1 (show 0 ≤ s / 2 by positivity)
              have h2 : (xfer q n w w' ^ 2) ^ (s / 2) = |xfer q n w w'| ^ s := by
                rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
                congr 1; push_cast; ring
              rwa [h2] at h1
            · rw [mul_zero]; positivity
    · have : A = 0 := by rw [hA, ← hχ0]; ring
      rw [this, Real.zero_rpow (by positivity), mul_zero]
      exact pairAvg_nonneg hd0 t fun w w' => by positivity
  · refine (pairAvg_rpow_le hd0 t _ hs (r := 4) hs4).trans ?_
    have e : pairAvg (d := d) (L := 2 * n) t (fun w w' => |xfer q n w w'| ^ (4 : ℝ)) =
        pairAvg (d := d) (L := 2 * n) t (fun w w' => xfer q n w w' ^ 4) := by
      congr 1; funext w w'
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]
    rw [e]
    exact Real.rpow_le_rpow (pairAvg_nonneg hd0 t fun w w' => by positivity) h4 (by positivity)

end Kpz.Singlet
