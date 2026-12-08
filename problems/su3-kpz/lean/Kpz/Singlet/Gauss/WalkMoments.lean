import Kpz.Singlet.Gauss.Tree

/-! # Moments of every order of the depth (lem:walk (i)) and of the depth difference

`E (R_l - v l)^{2k} ≤ C_k (l + 1)^k` for every `k` (`avg_dep_pow_le`), by the one-step expansion
`(y + z)^{2k+2} ≤ y^{2k+2} + (2k+2) y^{2k+1} z + 9^{k+1} (1 + y^{2k})` for `|z| ≤ 2`
(`pow_add_le`): the linear term has mean zero away from the root and is `≤ 0` at the root.
Under the two-measurement law both marginals are uniform, so the depth difference
`𝔑_j = R'_j - R_j` has `E 𝔑_j^{2k} ≤ 4^k C_k (j + 1)^k` (`pairAvg_depDiff_pow_le`, eq:depth-moments),
and `E |𝔑_j|^s ≤ C (j+1)^{s/2}` for every real `s > 0` (`pairAvg_depDiff_rpow_le`). -/

noncomputable section
open Finset

namespace Kpz.Singlet

variable {d L : ℕ}

/-- `|y|^m ≤ 1 + y^{2n}` for `m ≤ 2n`. -/
theorem abs_pow_le_one_add (y : ℝ) {m n : ℕ} (h : m ≤ 2 * n) : |y| ^ m ≤ 1 + y ^ (2 * n) := by
  have h0 : 0 ≤ y ^ (2 * n) := by rw [pow_mul]; positivity
  rcases le_total |y| 1 with hy | hy
  · have := pow_le_one₀ (abs_nonneg y) hy (n := m)
    linarith
  · have h1 : |y| ^ m ≤ |y| ^ (2 * n) := pow_le_pow_right₀ hy h
    rw [show |y| ^ (2 * n) = y ^ (2 * n) by rw [pow_mul, pow_mul, sq_abs]] at h1
    linarith

/-- The one-step expansion: `(y + z)^{2k+2} ≤ y^{2k+2} + (2k+2) y^{2k+1} z + 9^{k+1} (1 + y^{2k})`
for `|z| ≤ 2`. -/
theorem pow_add_le (y z : ℝ) (hz : |z| ≤ 2) (k : ℕ) :
    (y + z) ^ (2 * k + 2) ≤
      y ^ (2 * k + 2) + (2 * k + 2) * y ^ (2 * k + 1) * z + 9 ^ (k + 1) * (1 + y ^ (2 * k)) := by
  have hexp : (y + z) ^ (2 * k + 2) = ∑ m ∈ range (2 * k + 3),
      z ^ m * y ^ (2 * k + 2 - m) * ((2 * k + 2).choose m : ℝ) := by
    rw [add_comm, add_pow]
  rw [hexp, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_one,
    Nat.choose_one_right, Nat.sub_zero, zero_add]
  have hrest : ∑ m ∈ range (2 * k + 1),
      z ^ (m + 1 + 1) * y ^ (2 * k + 2 - (m + 1 + 1)) * ((2 * k + 2).choose (m + 1 + 1) : ℝ) ≤
        9 ^ (k + 1) * (1 + y ^ (2 * k)) := by
    have h3 : ∀ m ∈ range (2 * k + 1),
        z ^ (m + 1 + 1) * y ^ (2 * k + 2 - (m + 1 + 1)) * ((2 * k + 2).choose (m + 1 + 1) : ℝ) ≤
          (2 : ℝ) ^ (m + 1 + 1) * ((2 * k + 2).choose (m + 1 + 1) : ℝ) * (1 + y ^ (2 * k)) := by
      intro m hm
      rw [Finset.mem_range] at hm
      have hc : (0 : ℝ) ≤ ((2 * k + 2).choose (m + 2) : ℝ) := Nat.cast_nonneg _
      have hz' : |z ^ (m + 2)| ≤ 2 ^ (m + 2) := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg z) hz _
      have hy' : |y ^ (2 * k + 2 - (m + 2))| ≤ 1 + y ^ (2 * k) := by
        rw [abs_pow]; exact abs_pow_le_one_add y (by omega)
      calc z ^ (m + 1 + 1) * y ^ (2 * k + 2 - (m + 1 + 1)) * ((2 * k + 2).choose (m + 1 + 1) : ℝ)
          ≤ |z ^ (m + 2) * y ^ (2 * k + 2 - (m + 2))| * ((2 * k + 2).choose (m + 2) : ℝ) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hc
        _ ≤ (2 ^ (m + 2) * (1 + y ^ (2 * k))) * ((2 * k + 2).choose (m + 2) : ℝ) := by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hz' hy' (abs_nonneg _) (by positivity)) hc
        _ = _ := by ring
    refine (Finset.sum_le_sum h3).trans ?_
    rw [← Finset.sum_mul]
    have hy2 : 0 ≤ y ^ (2 * k) := by rw [pow_mul]; positivity
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    have h9 : (9 : ℝ) ^ (k + 1) = ∑ m ∈ range (2 * k + 1 + 1 + 1),
        (2 : ℝ) ^ m * ((2 * k + 2).choose m : ℝ) := by
      have := add_pow (2 : ℝ) 1 (2 * k + 2)
      simp only [one_pow, mul_one] at this
      rw [show 2 * k + 1 + 1 + 1 = 2 * k + 2 + 1 by ring, ← this, show (2 : ℝ) + 1 = 3 by norm_num,
        show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul]
      norm_num
    have hsplit : ∑ m ∈ range (2 * k + 1 + 1 + 1), (2 : ℝ) ^ m * ((2 * k + 2).choose m : ℝ) =
        ∑ i ∈ range (2 * k + 1), (2 : ℝ) ^ (i + 1 + 1) * ((2 * k + 2).choose (i + 1 + 1) : ℝ) +
          (2 : ℝ) ^ (0 + 1) * ((2 * k + 2).choose (0 + 1) : ℝ) +
          (2 : ℝ) ^ 0 * ((2 * k + 2).choose 0 : ℝ) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have : 0 ≤ (2 : ℝ) ^ (0 + 1) * ((2 * k + 2).choose (0 + 1) : ℝ) +
        (2 : ℝ) ^ 0 * ((2 * k + 2).choose 0 : ℝ) := by positivity
    rw [h9, hsplit]
    linarith
  have e : (2 * k + 2 - 1 : ℕ) = 2 * k + 1 := by omega
  have e2 : (((2 * k + 2 : ℕ) : ℝ)) = 2 * k + 2 := by push_cast; ring
  rw [e, e2]
  nlinarith [hrest]

/-- The constants of `avg_dep_pow_le`. -/
def walkC : ℕ → ℝ
  | 0 => 1
  | k + 1 => 9 ^ (k + 1) * (1 + walkC k)

theorem walkC_nonneg : ∀ k, 0 ≤ walkC k
  | 0 => zero_le_one
  | k + 1 => by have := walkC_nonneg k; unfold walkC; positivity

/-- **lem:walk (i)**, moments of every order: `E (R_l - v l)^{2k} ≤ C_k (l + 1)^k`. -/
theorem avg_dep_pow_le (hd : 2 ≤ d) (k : ℕ) {l : ℕ} (h : l ≤ L) :
    avg (fun w : Config d L => ((dep w l : ℝ) - vel d * l) ^ (2 * k)) ≤
      walkC k * ((l : ℝ) + 1) ^ k := by
  induction k generalizing l with
  | zero => simp only [mul_zero, pow_zero, walkC]; rw [avg_const (by omega)]; norm_num
  | succ k ihk =>
    induction l with
    | zero =>
      have : (fun w : Config d L => ((dep w 0 : ℝ) - vel d * (0 : ℕ)) ^ (2 * (k + 1))) =
          fun _ => 0 := by funext w; simp [dep]
      rw [this, avg_const (by omega)]
      have := walkC_nonneg (k + 1); positivity
    | succ l ih =>
      have ih := ih (by omega)
      have ihk := ihk (l := l) (by omega)
      obtain ⟨hp0, hp1⟩ := inv_d_bounds hd
      have hv0 := vel_nonneg hd
      have hv1 := vel_le_one hd
      have hd0 : (d : ℝ) ≠ 0 := by positivity
      rw [show 2 * (k + 1) = 2 * k + 2 by ring] at ih ⊢
      rw [avg_dep_succ (by omega) (by omega)
        (fun m => ((m : ℝ) - vel d * (l + 1 : ℕ)) ^ (2 * k + 2))]
      refine le_trans (avg_mono (G' := fun w => ((dep w l : ℝ) - vel d * l) ^ (2 * k + 2) +
        9 ^ (k + 1) * (1 + ((dep w l : ℝ) - vel d * l) ^ (2 * k))) fun w => ?_) ?_
      · set y := (dep w l : ℝ) - vel d * l with hy
        by_cases hs : stk w l = []
        · have h0 : (dep w l : ℝ) = 0 := by simp [dep, hs]
          rw [ite_eq_left hs, mul_div_cancel_left₀ _ hd0]
          have hyl : y ≤ 0 := by rw [hy, h0]; have : (0 : ℝ) ≤ l := Nat.cast_nonneg l; nlinarith
          have key := pow_add_le y (1 - vel d) (by rw [abs_le]; constructor <;> linarith) k
          have hodd : y ^ (2 * k + 1) ≤ 0 := Odd.pow_nonpos ⟨k, rfl⟩ hyl
          have : (2 * k + 2 : ℝ) * y ^ (2 * k + 1) * (1 - vel d) ≤ 0 := by
            have : (0 : ℝ) ≤ 2 * k + 2 := by positivity
            nlinarith [mul_nonpos_of_nonneg_of_nonpos this hodd]
          have e : ((1 : ℕ) : ℝ) - vel d * ((l + 1 : ℕ) : ℝ) = y + (1 - vel d) := by
            rw [hy, h0]; push_cast; ring
          rw [e]; linarith
        · have h1 : 1 ≤ dep w l := List.length_pos_iff.2 hs
          rw [ite_eq_right hs, two_point hd]
          have e1 : ((dep w l - 1 : ℕ) : ℝ) - vel d * ((l + 1 : ℕ) : ℝ) = y + (-1 - vel d) := by
            rw [hy]; push_cast [Nat.cast_sub h1]; ring
          have e2 : ((dep w l + 1 : ℕ) : ℝ) - vel d * ((l + 1 : ℕ) : ℝ) = y + (1 - vel d) := by
            rw [hy]; push_cast; ring
          rw [e1, e2]
          have k1 := pow_add_le y (-1 - vel d) (by rw [abs_le]; constructor <;> linarith) k
          have k2 := pow_add_le y (1 - vel d) (by rw [abs_le]; constructor <;> linarith) k
          have hmean : (1 / d : ℝ) * (-1 - vel d) + (1 - 1 / d) * (1 - vel d) = 0 := by
            rw [vel_eq]; ring
          have hp1' : 0 ≤ 1 - (1 / d : ℝ) := by linarith
          have := mul_le_mul_of_nonneg_left k1 hp0
          have := mul_le_mul_of_nonneg_left k2 hp1'
          have hlin : (1 / d : ℝ) * ((2 * k + 2) * y ^ (2 * k + 1) * (-1 - vel d)) +
              (1 - 1 / d) * ((2 * k + 2) * y ^ (2 * k + 1) * (1 - vel d)) = 0 := by
            have : (1 / d : ℝ) * ((2 * k + 2) * y ^ (2 * k + 1) * (-1 - vel d)) +
                (1 - 1 / d) * ((2 * k + 2) * y ^ (2 * k + 1) * (1 - vel d)) =
                (2 * k + 2) * y ^ (2 * k + 1) *
                  ((1 / d : ℝ) * (-1 - vel d) + (1 - 1 / d) * (1 - vel d)) := by ring
            rw [this, hmean, mul_zero]
          nlinarith
      · rw [avg_add, avg_mul_left, avg_add, avg_const (by omega)]
        have hC := walkC_nonneg k
        have hl1 : (1 : ℝ) ≤ (l : ℝ) + 1 := by have : (0 : ℝ) ≤ l := Nat.cast_nonneg l; linarith
        have hpk : (1 : ℝ) ≤ ((l : ℝ) + 1) ^ k := one_le_pow₀ hl1
        have hstep : ((l : ℝ) + 1) ^ (k + 1) + ((l : ℝ) + 1) ^ k ≤
            (((l + 1 : ℕ) : ℝ) + 1) ^ (k + 1) := by
          push_cast
          rw [pow_succ, pow_succ]
          have : 0 ≤ ((l : ℝ) + 1) ^ k := by positivity
          have : ((l : ℝ) + 1) ^ k ≤ ((l : ℝ) + 1 + 1) ^ k :=
            pow_le_pow_left₀ (by positivity) (by linarith) k
          nlinarith
        have h9 : (0 : ℝ) ≤ 9 ^ (k + 1) := by positivity
        have hW : walkC (k + 1) = 9 ^ (k + 1) * (1 + walkC k) := rfl
        calc avg (fun w : Config d L => ((dep w l : ℝ) - vel d * l) ^ (2 * k + 2)) +
              9 ^ (k + 1) * (1 + avg (fun w : Config d L => ((dep w l : ℝ) - vel d * l) ^ (2 * k)))
            ≤ walkC (k + 1) * ((l : ℝ) + 1) ^ (k + 1) +
                9 ^ (k + 1) * (1 + walkC k * ((l : ℝ) + 1) ^ k) := by
              gcongr
          _ ≤ walkC (k + 1) * ((l : ℝ) + 1) ^ (k + 1) + walkC (k + 1) * ((l : ℝ) + 1) ^ k := by
              rw [hW]
              have : 1 + walkC k * ((l : ℝ) + 1) ^ k ≤ (1 + walkC k) * ((l : ℝ) + 1) ^ k := by
                nlinarith
              nlinarith
          _ ≤ walkC (k + 1) * (((l + 1 : ℕ) : ℝ) + 1) ^ (k + 1) := by
              rw [← mul_add]
              exact mul_le_mul_of_nonneg_left hstep (walkC_nonneg _)

/-- `(a - b)^{2k} ≤ 4^k (a^{2k} + b^{2k})`. -/
theorem sub_pow_two_mul_le (a b : ℝ) (k : ℕ) :
    (a - b) ^ (2 * k) ≤ 4 ^ k * (a ^ (2 * k) + b ^ (2 * k)) := by
  have ha : 0 ≤ a ^ (2 * k) := by rw [pow_mul]; positivity
  have hb : 0 ≤ b ^ (2 * k) := by rw [pow_mul]; positivity
  have e : ∀ x : ℝ, x ^ (2 * k) = |x| ^ (2 * k) := fun x => by rw [pow_mul, pow_mul, sq_abs]
  rw [e (a - b), e a, e b]
  have h4 : (4 : ℝ) ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
  rw [h4]
  rcases le_total |a| |b| with h | h
  · have : |a - b| ≤ 2 * |b| := by
      have := abs_sub a b; linarith
    calc |a - b| ^ (2 * k) ≤ (2 * |b|) ^ (2 * k) := pow_le_pow_left₀ (abs_nonneg _) this _
      _ = 2 ^ (2 * k) * |b| ^ (2 * k) := by rw [mul_pow]
      _ ≤ _ := by rw [e a, e b] at *; nlinarith [pow_nonneg (abs_nonneg a) (2 * k),
                  pow_pos (show (0 : ℝ) < 2 by norm_num) (2 * k)]
  · have : |a - b| ≤ 2 * |a| := by
      have := abs_sub a b; linarith
    calc |a - b| ^ (2 * k) ≤ (2 * |a|) ^ (2 * k) := pow_le_pow_left₀ (abs_nonneg _) this _
      _ = 2 ^ (2 * k) * |a| ^ (2 * k) := by rw [mul_pow]
      _ ≤ _ := by nlinarith [pow_nonneg (abs_nonneg b) (2 * k),
                  pow_pos (show (0 : ℝ) < 2 by norm_num) (2 * k)]

/-- **eq:depth-moments** (even orders): under the two-measurement law,
`E (R'_j - R_j)^{2k} ≤ 4^k · 2 C_k (j + 1)^k`. -/
theorem pairAvg_depDiff_pow_le (hd : 2 ≤ d) (t : ℝ) (k : ℕ) {j : ℕ} (hj : j ≤ L) :
    pairAvg t (fun w w' : Config d L => ((dep w' j : ℝ) - dep w j) ^ (2 * k)) ≤
      4 ^ k * (2 * walkC k) * ((j : ℝ) + 1) ^ k := by
  have hpt : ∀ w w' : Config d L, ((dep w' j : ℝ) - dep w j) ^ (2 * k) ≤
      4 ^ k * (((dep w' j : ℝ) - vel d * j) ^ (2 * k) + ((dep w j : ℝ) - vel d * j) ^ (2 * k)) :=
    fun w w' => by
      have := sub_pow_two_mul_le ((dep w' j : ℝ) - vel d * j) ((dep w j : ℝ) - vel d * j) k
      rwa [show ((dep w' j : ℝ) - vel d * j) - ((dep w j : ℝ) - vel d * j) =
        (dep w' j : ℝ) - dep w j by ring] at this
  refine (pairAvg_mono t hpt).trans ?_
  rw [pairAvg_mul_left, pairAvg_add, pairAvg_snd t (fun w' => ((dep w' j : ℝ) - vel d * j) ^ (2 * k)),
    pairAvg_fst t (fun w => ((dep w j : ℝ) - vel d * j) ^ (2 * k))]
  have := avg_dep_pow_le (L := L) hd k hj
  have h4 : (0 : ℝ) ≤ 4 ^ k := by positivity
  nlinarith

/-- **eq:depth-moments**, every real order: `E |R'_j - R_j|^s ≤ C_s (j + 1)^{s/2}`. -/
theorem pairAvg_depDiff_rpow_le (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) (t : ℝ) (j : ℕ), j ≤ L →
      pairAvg t (fun w w' : Config d L => |(dep w' j : ℝ) - dep w j| ^ s) ≤
        C * ((j : ℝ) + 1) ^ (s / 2) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (s / 2)
  have hk0 : 0 < k := by
    have : (0 : ℝ) < k := by linarith
    exact_mod_cast this
  set B : ℝ := 4 ^ k * (2 * walkC k) with hB
  have hB0 : 0 ≤ B := by have := walkC_nonneg k; positivity
  refine ⟨B ^ (s / (2 * k)), Real.rpow_nonneg hB0 _, fun L t j hj => ?_⟩
  have h2k : (0 : ℝ) < 2 * k := by positivity
  have hsr : s ≤ (2 * k : ℕ) := by push_cast; linarith
  refine (pairAvg_rpow_le (by omega) t _ hs hsr).trans ?_
  have hev : pairAvg t (fun w w' : Config d L => |(dep w' j : ℝ) - dep w j| ^ ((2 * k : ℕ) : ℝ)) =
      pairAvg t (fun w w' : Config d L => ((dep w' j : ℝ) - dep w j) ^ (2 * k)) := by
    congr 1; funext w w'
    rw [Real.rpow_natCast, pow_mul, pow_mul, sq_abs]
  rw [hev]
  have hle := pairAvg_depDiff_pow_le (L := L) hd t k hj
  have hnn : 0 ≤ pairAvg t (fun w w' : Config d L => ((dep w' j : ℝ) - dep w j) ^ (2 * k)) :=
    pairAvg_nonneg (by omega) t fun w w' => by rw [pow_mul]; positivity
  have hj1 : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
  calc pairAvg t (fun w w' : Config d L => ((dep w' j : ℝ) - dep w j) ^ (2 * k)) ^ (s / ((2 * k : ℕ) : ℝ))
      ≤ (B * ((j : ℝ) + 1) ^ k) ^ (s / ((2 * k : ℕ) : ℝ)) :=
        Real.rpow_le_rpow hnn hle (by positivity)
    _ = B ^ (s / (2 * k)) * ((j : ℝ) + 1) ^ (s / 2) := by
        rw [Real.mul_rpow hB0 (by positivity), ← Real.rpow_natCast ((j : ℝ) + 1) k,
          ← Real.rpow_mul hj1]
        push_cast
        congr 2
        field_simp

end Kpz.Singlet
