import Kpz.Noise.Pair

/-! The corrector of thm:noise-diffusion.

For a profile `β` on the ring with `β(0) = 0`, `β(1) = 1`, `β(-1) = 0`, the corrector is
`f = c Σ_x φ(x) Σ_y β(y - x) F_{x,y}`. It is orthogonal to the wave, and the gradient
`(∇f)_j` differs from the current `h_j` by a combination of the `F_{xy}` in which the contact
term has cancelled; the weights of this combination are computed bond by bond. For the tent
profile `β(m) = (1 - (m - 1)/R)_+` this gives `‖∇f - h‖² ≤ a² (3/R + 2 κ² R)` and
`‖f‖² ≤ a² R`. The constants are not optimized: the orthogonality of the `F_{xy}` is used through
the bound `‖Σ V F‖² ≤ 4χ Σ |V|²`, which loses a factor two against the exact computation of the
manuscript and does not need the third sites to be distinct. -/

noncomputable section
open Matrix Finset
open scoped ComplexConjugate InnerProductSpace

namespace Kpz.Noise

open HilbertSchmidt

variable {d L : ℕ} [NeZero L]

/-- The weight `φ(x) β(y - x)` of the pair `(x, y)` in the corrector. -/
def Wt (φ : Fin L → ℂ) (β : Fin L → ℝ) (p : Fin L × Fin L) : ℂ := φ p.1 * (β (p.2 - p.1) : ℂ)

/-- The weight of the current `h_j`: `2 φ(j) F_{j,j+1} = φ(j) (F_{j,j+1} - F_{j+1,j})`. -/
def Kt (φ : Fin L → ℂ) (j : Fin L) (p : Fin L × Fin L) : ℂ :=
  φ j * ((if p = (j, j + 1) then 1 else 0) - (if p = (j + 1, j) then 1 else 0))

/-- The weight of `(1 - U_j) f - 2 φ(j) F_{j,j+1}`. -/
def Vt (φ : Fin L → ℂ) (β : Fin L → ℝ) (j : Fin L) (p : Fin L × Fin L) : ℂ :=
  Wt φ β p - Wt φ β (Equiv.swap j (j + 1) p.1, Equiv.swap j (j + 1) p.2) - Kt φ j p

/-- The squared increments `|β(n) - z β(n-1)|²` away from the contact. -/
def T1 (z : ℂ) (β : Fin L → ℝ) (n : Fin L) : ℝ :=
  if n = 0 ∨ n = 1 then 0 else ‖(β n : ℂ) - z * (β (n - 1) : ℂ)‖ ^ 2

/-- The squared increments `(β(n) - β(n-1))²` away from the contact. -/
def T2 (β : Fin L → ℝ) (n : Fin L) : ℝ :=
  if n = 0 ∨ n = 1 then 0 else (β n - β (n - 1)) ^ 2

theorem T1_nonneg (z : ℂ) (β : Fin L → ℝ) (n : Fin L) : 0 ≤ T1 z β n := by
  unfold T1; split_ifs <;> positivity

theorem T2_nonneg (β : Fin L → ℝ) (n : Fin L) : 0 ≤ T2 β n := by
  unfold T2; split_ifs <;> positivity

theorem succ_ne_self (hL : 2 ≤ L) (j : Fin L) : j + 1 ≠ j := by
  intro h
  have h1 : (1 : Fin L) = 0 := by
    have := congrArg (fun t => t - j) h
    simpa using this
  have := congrArg Fin.val h1
  rw [Fin.val_one', Fin.val_zero, Nat.one_mod_eq_one.2 (by omega)] at this
  exact one_ne_zero this

/-- The weights of `(1 - U_j) f - 2 φ(j) F_{j,j+1}`, pair by pair (proof of thm:noise-diffusion). -/
theorem norm_Vt_sq_le (hL : 2 ≤ L) {φ : Fin L → ℂ} (hφ : IsChar φ) (β : Fin L → ℝ)
    (h0 : β 0 = 0) (h1 : β 1 = 1) (hm : β (-1) = 0) (j x y : Fin L) :
    ‖Vt φ β j (x, y)‖ ^ 2 ≤
      ((if x = j then 1 else 0) + (if x = j + 1 then 1 else 0)) * T1 (φ 1) β (y - j) +
      ((if y = j then 1 else 0) + (if y = j + 1 then 1 else 0)) * T2 β (j + 1 - x) := by
  have hne : j + 1 ≠ j := succ_ne_self hL j
  have hne' : j ≠ j + 1 := hne.symm
  have hT1 := T1_nonneg (φ 1) β (y - j)
  have hT2 := T2_nonneg β (j + 1 - x)
  have hA : (0 : ℝ) ≤ (if x = j then 1 else 0) + (if x = j + 1 then 1 else 0) := by
    split_ifs <;> norm_num
  have hB : (0 : ℝ) ≤ (if y = j then 1 else 0) + (if y = j + 1 then 1 else 0) := by
    split_ifs <;> norm_num
  have hzero : Vt φ β j (x, y) = 0 →
      ‖Vt φ β j (x, y)‖ ^ 2 ≤
      ((if x = j then 1 else 0) + (if x = j + 1 then 1 else 0)) * T1 (φ 1) β (y - j) +
      ((if y = j then 1 else 0) + (if y = j + 1 then 1 else 0)) * T2 β (j + 1 - x) := by
    intro h
    rw [h, norm_zero, zero_pow two_ne_zero]
    exact add_nonneg (mul_nonneg hA hT1) (mul_nonneg hB hT2)
  have hφj : φ (j + 1) = φ j * φ 1 := hφ.map_add j 1
  -- the two nonzero shapes
  have shape1 : ∀ y : Fin L, y ≠ j → y ≠ j + 1 →
      ‖φ j * (β (y - j) : ℂ) - φ (j + 1) * (β (y - (j + 1)) : ℂ)‖ ^ 2 = T1 (φ 1) β (y - j) := by
    intro y hy1 hy2
    have e1 : y - j ≠ 0 := sub_ne_zero.2 hy1
    have e2 : y - j ≠ 1 := fun h => hy2 (by rw [← h]; abel)
    unfold T1
    rw [ite_eq_right (by tauto), hφj, show y - (j + 1) = y - j - 1 by abel,
      show φ j * (β (y - j) : ℂ) - φ j * φ 1 * (β (y - j - 1) : ℂ)
        = φ j * ((β (y - j) : ℂ) - φ 1 * (β (y - j - 1) : ℂ)) by ring,
      norm_mul, hφ.norm_eq, one_mul]
  have shape2 : ∀ x : Fin L, x ≠ j → x ≠ j + 1 →
      ‖φ x * (β (j - x) : ℂ) - φ x * (β (j + 1 - x) : ℂ)‖ ^ 2 = T2 β (j + 1 - x) := by
    intro x hx1 hx2
    have e1 : j + 1 - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx2)
    have e2 : j + 1 - x ≠ 1 := fun h => hx1 (by
      have := congrArg (fun t => j + 1 - t) h
      simp only [sub_sub_cancel] at this
      rw [this]; abel)
    unfold T2
    rw [ite_eq_right (by tauto), show j + 1 - x - 1 = j - x by abel, ← mul_sub, norm_mul,
      hφ.norm_eq, one_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  by_cases hx1 : x = j
  · subst hx1
    by_cases hy1 : y = x
    · subst hy1
      apply hzero
      simp [Vt, Wt, Kt, h0, hne']
    · by_cases hy2 : y = x + 1
      · subst hy2
        apply hzero
        simp only [Vt, Wt, Kt, Equiv.swap_apply_left, Equiv.swap_apply_right]
        rw [show x + 1 - x = (1 : Fin L) by abel, show x - (x + 1) = (-1 : Fin L) by abel, h1, hm]
        simp [hne]
      · have : Vt φ β x (x, y)
            = φ x * (β (y - x) : ℂ) - φ (x + 1) * (β (y - (x + 1)) : ℂ) := by
          simp [Vt, Wt, Kt, Equiv.swap_apply_of_ne_of_ne hy1 hy2, hy2, hne']
        rw [this, shape1 y hy1 hy2, ite_eq_left rfl, ite_eq_right hne']
        nlinarith [mul_nonneg hB hT2]
  · by_cases hx2 : x = j + 1
    · subst hx2
      by_cases hy1 : y = j
      · subst hy1
        apply hzero
        simp only [Vt, Wt, Kt, Equiv.swap_apply_left, Equiv.swap_apply_right]
        rw [show y + 1 - y = (1 : Fin L) by abel, show y - (y + 1) = (-1 : Fin L) by abel, h1, hm]
        simp [hne]
      · by_cases hy2 : y = j + 1
        · subst hy2
          apply hzero
          simp [Vt, Wt, Kt, h0, hne]
        · have : Vt φ β j (j + 1, y)
              = -(φ j * (β (y - j) : ℂ) - φ (j + 1) * (β (y - (j + 1)) : ℂ)) := by
            simp [Vt, Wt, Kt, Equiv.swap_apply_of_ne_of_ne hy1 hy2, hy1, hne]
          rw [this, norm_neg, shape1 y hy1 hy2, ite_eq_right hne, ite_eq_left rfl]
          nlinarith [mul_nonneg hB hT2]
    · by_cases hy1 : y = j
      · subst hy1
        have : Vt φ β y (x, y)
            = φ x * (β (y - x) : ℂ) - φ x * (β (y + 1 - x) : ℂ) := by
          simp [Vt, Wt, Kt, Equiv.swap_apply_of_ne_of_ne hx1 hx2, hx1, hx2]
        rw [this, shape2 x hx1 hx2, ite_eq_left rfl, ite_eq_right hne']
        nlinarith [mul_nonneg hA hT1]
      · by_cases hy2 : y = j + 1
        · subst hy2
          have : Vt φ β j (x, j + 1)
              = -(φ x * (β (j - x) : ℂ) - φ x * (β (j + 1 - x) : ℂ)) := by
            simp [Vt, Wt, Kt, Equiv.swap_apply_of_ne_of_ne hx1 hx2, hx1, hx2]
          rw [this, norm_neg, shape2 x hx1 hx2, ite_eq_right hne, ite_eq_left rfl]
          nlinarith [mul_nonneg hA hT1]
        · apply hzero
          simp [Vt, Wt, Kt, Equiv.swap_apply_of_ne_of_ne hx1 hx2,
            Equiv.swap_apply_of_ne_of_ne hy1 hy2, hx1, hx2]

theorem sum_norm_Vt_sq_le (hL : 2 ≤ L) {φ : Fin L → ℂ} (hφ : IsChar φ) (β : Fin L → ℝ)
    (h0 : β 0 = 0) (h1 : β 1 = 1) (hm : β (-1) = 0) (j : Fin L) :
    ∑ p, ‖Vt φ β j p‖ ^ 2 ≤ 2 * ∑ n, (T1 (φ 1) β n + T2 β n) := by
  have hne : j + 1 ≠ j := succ_ne_self hL j
  rw [Fintype.sum_prod_type]
  calc ∑ x, ∑ y, ‖Vt φ β j (x, y)‖ ^ 2
      ≤ ∑ x, ∑ y, (((if x = j then 1 else 0) + (if x = j + 1 then 1 else 0)) *
            T1 (φ 1) β (y - j) +
          ((if y = j then 1 else 0) + (if y = j + 1 then 1 else 0)) * T2 β (j + 1 - x)) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
          norm_Vt_sq_le hL hφ β h0 h1 hm j x y
    _ = 2 * ∑ n, (T1 (φ 1) β n + T2 β n) := by
        have e1 : ∑ y : Fin L, T1 (φ 1) β (y - j) = ∑ n, T1 (φ 1) β n :=
          Equiv.sum_comp (Equiv.subRight j) _
        have e2 : ∑ x : Fin L, T2 β (j + 1 - x) = ∑ n, T2 β n :=
          Equiv.sum_comp (Equiv.subLeft (j + 1)) _
        have e3 : ∀ t : Fin L, ∑ x : Fin L, ((if x = t then (1 : ℝ) else 0)) = 1 := fun t => by
          simp
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, e1, e2, e3]
        ring

/-! ### The tent profile -/

/-- The tent profile `b_m = (1 - (m-1)/R)_+` for `m ≥ 1`, with `b_0 = 0` (proof of thm:noise-diffusion). -/
def tent (R m : ℕ) : ℝ := if m = 0 then 0 else max 0 (1 - ((m : ℝ) - 1) / R)

/-- The tent profile on the ring. -/
def beta (R : ℕ) (n : Fin L) : ℝ := tent R n.val

theorem tent_nonneg (R m : ℕ) : 0 ≤ tent R m := by
  unfold tent; split_ifs
  · exact le_rfl
  · exact le_max_left _ _

theorem tent_le_one (R m : ℕ) : tent R m ≤ 1 := by
  unfold tent; split_ifs with h
  · exact zero_le_one
  · refine max_le zero_le_one ?_
    have : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
    have : 0 ≤ ((m : ℝ) - 1) / R := div_nonneg (by linarith) (Nat.cast_nonneg R)
    linarith

theorem tent_eq_zero {R m : ℕ} (hR : 1 ≤ R) (hm : R + 1 ≤ m) : tent R m = 0 := by
  unfold tent; split_ifs with h
  · rfl
  · refine max_eq_left ?_
    have hR' : (0 : ℝ) < R := by exact_mod_cast hR
    have : (R : ℝ) + 1 ≤ m := by exact_mod_cast hm
    rw [sub_nonpos, le_div_iff₀ hR']
    linarith

theorem tent_step {R m : ℕ} (hR : 1 ≤ R) (hm : 1 ≤ m) : |tent R (m + 1) - tent R m| ≤ 1 / R := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  unfold tent
  rw [ite_eq_right (by omega), ite_eq_right (by omega), max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
  have : 1 - (((m + 1 : ℕ) : ℝ) - 1) / R - (1 - ((m : ℝ) - 1) / R) = -(1 / R) := by
    push_cast; field_simp; ring
  rw [this, abs_neg, abs_of_pos (by positivity)]

theorem val_one_of_two_le (hL : 2 ≤ L) : ((1 : Fin L) : ℕ) = 1 := by
  rw [Fin.val_one', Nat.one_mod_eq_one.2 (by omega)]

theorem val_sub_one {n : Fin L} (hL : 2 ≤ L) (hn : n ≠ 0) : ((n - 1 : Fin L) : ℕ) = n.val - 1 := by
  have hpos : 0 < n.val := Nat.pos_of_ne_zero fun h => hn (Fin.ext h)
  have hlt : n.val - 1 < L := by omega
  have : (⟨n.val - 1, hlt⟩ : Fin L) + 1 = n := by
    apply Fin.ext
    rw [Fin.val_add, val_one_of_two_le hL]
    simp only []
    rw [Nat.sub_add_cancel hpos, Nat.mod_eq_of_lt n.isLt]
  rw [← eq_sub_of_add_eq this]

theorem val_neg_one (hL : 2 ≤ L) : ((-1 : Fin L) : ℕ) = L - 1 := by
  have hlt : L - 1 < L := by omega
  have : (⟨L - 1, hlt⟩ : Fin L) + 1 = 0 := by
    apply Fin.ext
    rw [Fin.val_add, val_one_of_two_le hL]
    simp only [Fin.val_zero]
    rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
  rw [← eq_neg_of_add_eq_zero_left this]

theorem beta_zero (R : ℕ) : beta R (0 : Fin L) = 0 := by
  unfold beta tent; simp

theorem beta_one (hL : 2 ≤ L) (R : ℕ) : beta R (1 : Fin L) = 1 := by
  unfold beta tent
  rw [val_one_of_two_le hL]
  simp

theorem beta_neg_one {R : ℕ} (hR : 1 ≤ R) (hL : R + 2 ≤ L) : beta R (-1 : Fin L) = 0 := by
  unfold beta
  rw [val_neg_one (by omega)]
  exact tent_eq_zero hR (by omega)

omit [NeZero L] in
/-- Counting the sites of a window of the ring. -/
theorem sum_window_le (a b : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∑ n : Fin L, (if a ≤ n.val ∧ n.val ≤ b then c else 0) ≤ (b + 1 - a : ℕ) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hc
  have : (Finset.univ.filter fun n : Fin L => a ≤ n.val ∧ n.val ≤ b).card
      ≤ (Finset.Icc a b).card :=
    Finset.card_le_card_of_injOn (fun n => n.val) (fun n hn => by
      simpa [Finset.mem_Icc] using hn) (Fin.val_injective.injOn)
  rw [Nat.card_Icc] at this
  exact_mod_cast this

theorem T2_beta_le (hL : 2 ≤ L) {R : ℕ} (hR : 1 ≤ R) (n : Fin L) :
    T2 (beta R) n ≤ if 2 ≤ n.val ∧ n.val ≤ R + 1 then 1 / (R : ℝ) ^ 2 else 0 := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  unfold T2
  split_ifs with h1 h2 h2
  · positivity
  · exact le_rfl
  · -- inside the window
    have hn0 : n ≠ 0 := fun h => h1 (Or.inl h)
    unfold beta
    rw [val_sub_one hL hn0]
    have := tent_step (m := n.val - 1) hR (by omega)
    rw [Nat.sub_add_cancel (by omega)] at this
    rw [← sq_abs, one_div, ← inv_pow, ← one_div]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  · -- beyond the window
    have hn0 : n ≠ 0 := fun h => h1 (Or.inl h)
    have hn1 : n.val ≠ 1 := fun h => h1 (Or.inr (Fin.ext (by rw [h, val_one_of_two_le hL])))
    have hnv : n.val ≠ 0 := fun h => hn0 (Fin.ext h)
    unfold beta
    rw [val_sub_one hL hn0, tent_eq_zero hR (by omega), tent_eq_zero hR (by omega)]
    simp

theorem T1_beta_le (hL : 2 ≤ L) {R : ℕ} (hR : 1 ≤ R) (z : ℂ) (n : Fin L) :
    T1 z (beta R) n
      ≤ if 2 ≤ n.val ∧ n.val ≤ R + 1 then 2 / (R : ℝ) ^ 2 + 2 * ‖1 - z‖ ^ 2 else 0 := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  unfold T1
  split_ifs with h1 h2 h2
  · positivity
  · exact le_rfl
  · have hn0 : n ≠ 0 := fun h => h1 (Or.inl h)
    have e : ((beta R n : ℝ) : ℂ) - z * (beta R (n - 1) : ℂ)
        = ((beta R n - beta R (n - 1) : ℝ) : ℂ) + (1 - z) * (beta R (n - 1) : ℂ) := by
      push_cast; ring
    have b1 : |beta R n - beta R (n - 1)| ≤ 1 / R := by
      unfold beta
      rw [val_sub_one hL hn0]
      have := tent_step (m := n.val - 1) hR (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at this
    have b2 : ‖(1 - z) * (beta R (n - 1) : ℂ)‖ ≤ ‖1 - z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ beta R (n - 1) from tent_nonneg _ _)]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (show beta R (n - 1) ≤ 1 from tent_le_one _ _)
    have b3 : ‖((beta R n : ℝ) : ℂ) - z * (beta R (n - 1) : ℂ)‖ ≤ 1 / R + ‖1 - z‖ := by
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ b2)
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact b1
    have b4 : (0 : ℝ) ≤ 1 / R := by positivity
    have b5 := norm_nonneg (1 - z)
    have b6 := norm_nonneg (((beta R n : ℝ) : ℂ) - z * (beta R (n - 1) : ℂ))
    have b7 : (1 / (R : ℝ)) ^ 2 = 1 / (R : ℝ) ^ 2 := by rw [one_div, inv_pow, one_div]
    have b8 : 2 / (R : ℝ) ^ 2 = 2 * (1 / (R : ℝ)) ^ 2 := by rw [b7]; ring
    rw [b8]
    nlinarith [sq_nonneg (1 / (R : ℝ) - ‖1 - z‖)]
  · have hn0 : n ≠ 0 := fun h => h1 (Or.inl h)
    have hn1 : n.val ≠ 1 := fun h => h1 (Or.inr (Fin.ext (by rw [h, val_one_of_two_le hL])))
    have hnv : n.val ≠ 0 := fun h => hn0 (Fin.ext h)
    unfold beta
    rw [val_sub_one hL hn0, tent_eq_zero hR (by omega), tent_eq_zero hR (by omega)]
    simp

/-- The gradient error of the tent profile: `Σ (T₁ + T₂) ≤ 3/R + 2 κ² R`. -/
theorem sum_T_beta_le (hL : 2 ≤ L) {R : ℕ} (hR : 1 ≤ R) (z : ℂ) :
    ∑ n : Fin L, (T1 z (beta R) n + T2 (beta R) n) ≤ 3 / R + 2 * ‖1 - z‖ ^ 2 * R := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  calc ∑ n : Fin L, (T1 z (beta R) n + T2 (beta R) n)
      ≤ ∑ n : Fin L, (if 2 ≤ n.val ∧ n.val ≤ R + 1 then
          3 / (R : ℝ) ^ 2 + 2 * ‖1 - z‖ ^ 2 else 0) := by
        refine Finset.sum_le_sum fun n _ => ?_
        have h1 := T1_beta_le hL hR z n
        have h2 := T2_beta_le hL hR n
        have e : 3 / (R : ℝ) ^ 2 = 2 / (R : ℝ) ^ 2 + 1 / (R : ℝ) ^ 2 := by ring
        split_ifs at h1 h2 ⊢ with h
        · linarith
        · linarith
    _ ≤ (R + 1 + 1 - 2 : ℕ) * (3 / (R : ℝ) ^ 2 + 2 * ‖1 - z‖ ^ 2) :=
        sum_window_le 2 (R + 1) (by positivity)
    _ = 3 / R + 2 * ‖1 - z‖ ^ 2 * R := by
        rw [show R + 1 + 1 - 2 = R by omega]
        field_simp

omit [NeZero L] in
/-- The norm of the tent profile: `Σ β² ≤ R`. -/
theorem sum_beta_sq_le {R : ℕ} (hR : 1 ≤ R) : ∑ n : Fin L, beta R n ^ 2 ≤ R := by
  calc ∑ n : Fin L, beta R n ^ 2
      ≤ ∑ n : Fin L, (if 1 ≤ n.val ∧ n.val ≤ R then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun n _ => ?_
        have h0 := tent_nonneg R n.val
        have h1 := tent_le_one R n.val
        unfold beta
        split_ifs with h
        · nlinarith
        · by_cases hn : n.val = 0
          · rw [hn]; unfold tent; simp
          · rw [tent_eq_zero hR (by omega)]; simp
    _ ≤ (R + 1 - 1 : ℕ) * (1 : ℝ) := sum_window_le 1 R zero_le_one
    _ = R := by simp

/-! ### The corrector as an operator -/

/-- The corrector `f = c Σ_{x,y} φ(x) β(y - x) F_{x,y}` (proof of thm:noise-diffusion). -/
def corrector (lam : Fin d → ℝ) (φ : Fin L → ℂ) (β : Fin L → ℝ) (c : ℂ) : Op d L :=
  c • pairSum lam (Wt φ β)

omit [NeZero L] in
/-- The corrector is orthogonal to the wave. -/
theorem ip_waveD_corrector (lam : Fin d → ℝ) (φ ψ : Fin L → ℂ) (β : Fin L → ℝ) (c : ℂ) :
    ip (waveD lam ψ : Op d L) (corrector lam φ β c) = 0 := by
  unfold corrector
  rw [waveD_eq_diagonal, ← inner_eq_ip, inner_smul_right, inner_eq_ip, ip_diagonal_pairSum,
    mul_zero]

theorem norm_corrector_sq_le (lam : Fin d → ℝ) (hlam : ∑ a, lam a = 0) (hχ : 0 ≤ chiD lam)
    {φ : Fin L → ℂ} (hφ : IsChar φ) (β : Fin L → ℝ) (c : ℂ) :
    ‖(corrector lam φ β c : Op d L)‖ ^ 2
      ≤ ‖c‖ ^ 2 * (4 * chiD lam * (L * ∑ n, β n ^ 2)) := by
  unfold corrector
  rw [norm_smul, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_pairSum_sq_le lam hlam hχ _).trans (le_of_eq ?_)
  congr 1
  rw [Fintype.sum_prod_type]
  have : ∀ x : Fin L, ∑ y : Fin L, ‖Wt φ β (x, y)‖ ^ 2 = ∑ n, β n ^ 2 := by
    intro x
    rw [← Equiv.sum_comp (Equiv.subRight x) fun n => β n ^ 2]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold Wt
    rw [norm_mul, hφ.norm_eq, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rfl
  rw [Finset.sum_congr rfl fun x _ => this x, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

theorem pairSum_Kt (lam : Fin d → ℝ) (φ : Fin L → ℂ) (j : Fin L) :
    (pairSum lam (Kt φ j) : Op d L) = (2 * φ j) • Fp lam j (j + 1) := by
  unfold pairSum Kt
  simp only [mul_sub, sub_smul, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Fp_swap lam j (j + 1)]
  module

/-- `(1 - U_j) f - 2 c φ(j) F_{j,j+1} = c Σ V_j(x,y) F_{x,y}`. -/
theorem corrector_sub_conj (lam : Fin d → ℝ) (φ : Fin L → ℂ) (β : Fin L → ℝ) (c : ℂ)
    (j : Fin L) :
    (corrector lam φ β c : Op d L) - bondSwap j * corrector lam φ β c * bondSwap j
        - c • ((2 * φ j) • Fp lam j (j + 1))
      = c • pairSum lam (Vt φ β j) := by
  unfold bondSwap corrector
  rw [swapOp_conj, next_eq, relabel_smul, relabel_pairSum, Equiv.symm_swap, ← pairSum_Kt,
    ← smul_sub, ← smul_sub, ← pairSum_sub, ← pairSum_sub]
  rfl

/-- The current `h = δ⁻¹ T∇e_k`: `h_j = a (2Lχ)^{-1/2} φ(j) F_{j,j+1}` (proof of thm:noise-diffusion). -/
theorem tw_grad_waveD (hL : 2 ≤ L) (a : ℝ) (lam : Fin d → ℝ) {φ : Fin L → ℂ} (hφ : IsChar φ)
    (j : Fin L) :
    tw a (grad (waveD lam φ : Op d L)) j
      = ((a : ℂ) * ((1 / √(L * chiD lam) : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) * φ j * (1 - φ 1)) •
        Fp lam j (j + 1) := by
  rw [tw_apply, grad_apply, waveD_sub_conj hL lam hφ]
  unfold Fp bondSwap
  rw [next_eq]
  simp only [Matrix.mul_smul, smul_smul]
  congr 1
  ring

/-- The corrector of the tent profile (proof of thm:noise-diffusion): it is orthogonal to the wave,
`‖∇f - h‖² ≤ a² (3/R + 2 κ² R)` and `‖f‖² ≤ a² R`. -/
theorem exists_corrector (a : ℝ) (lam : Fin d → ℝ) (hlam : ∑ b, lam b = 0)
    (hχ : 0 < chiD lam) {φ : Fin L → ℂ} (hφ : IsChar φ) (hδ : 1 - φ 1 ≠ 0) {R : ℕ}
    (hR : 1 ≤ R) (hL : R + 2 ≤ L) :
    ∃ f : Op d L, ip (waveD lam φ) f = 0 ∧
      ‖grad f - (1 - φ 1)⁻¹ • tw a (grad (waveD lam φ : Op d L))‖ ^ 2
        ≤ a ^ 2 * (3 / R + 2 * ‖1 - φ 1‖ ^ 2 * R) ∧
      ‖f‖ ^ 2 ≤ a ^ 2 * R := by
  have hL2 : 2 ≤ L := by omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hLχ : 0 < L * chiD lam := mul_pos hLpos hχ
  set c0 : ℝ := 1 / √(L * chiD lam) with hc0
  set c : ℂ := (a : ℂ) * (c0 : ℂ) / 2 with hc
  have hc0sq : c0 ^ 2 = 1 / (L * chiD lam) := by
    rw [hc0, div_pow, one_pow, Real.sq_sqrt hLχ.le]
  have hcn : ‖c‖ ^ 2 = a ^ 2 / (4 * (L * chiD lam)) := by
    rw [hc, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, div_pow, mul_pow, sq_abs, sq_abs, hc0sq]
    norm_num
    ring
  refine ⟨corrector lam φ (beta R) c, ip_waveD_corrector lam φ φ (beta R) c, ?_, ?_⟩
  · -- the gradient error
    have hcomp : ∀ j : Fin L,
        (grad (corrector lam φ (beta R) c : Op d L)
          - (1 - φ 1)⁻¹ • tw a (grad (waveD lam φ : Op d L))) j
          = (((1 / √2 : ℝ) : ℂ) * c) • pairSum lam (Vt φ (beta R) j) := by
      intro j
      rw [PiLp.sub_apply, PiLp.smul_apply, grad_apply, tw_grad_waveD hL2 a lam hφ,
        mul_smul ((1 / √2 : ℝ) : ℂ) c, ← corrector_sub_conj lam φ (beta R) c j]
      simp only [smul_sub, smul_smul]
      congr 2
      rw [hc, hc0]
      field_simp
    rw [PiLp.norm_sq_eq_of_L2]
    have hbound : ∀ j : Fin L,
        ‖(grad (corrector lam φ (beta R) c : Op d L)
          - (1 - φ 1)⁻¹ • tw a (grad (waveD lam φ : Op d L))) j‖ ^ 2
          ≤ a ^ 2 / L * (3 / R + 2 * ‖1 - φ 1‖ ^ 2 * R) := by
      intro j
      rw [hcomp j, norm_smul, mul_pow, norm_mul, mul_pow, hcn, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      have h1 := norm_pairSum_sq_le lam hlam hχ.le (Vt φ (beta R) j)
      have h2 := sum_norm_Vt_sq_le hL2 hφ (beta R) (beta_zero R) (beta_one hL2 R)
        (beta_neg_one hR hL) j
      have h3 := sum_T_beta_le hL2 hR (φ 1)
      have h4 : ‖(pairSum lam (Vt φ (beta R) j) : Op d L)‖ ^ 2
          ≤ 4 * chiD lam * (2 * (3 / R + 2 * ‖1 - φ 1‖ ^ 2 * R)) :=
        h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (by norm_num)))
          (by positivity))
      have h5 : (0 : ℝ) ≤ 1 / 2 * (a ^ 2 / (4 * (L * chiD lam))) := by positivity
      refine (mul_le_mul_of_nonneg_left h4 h5).trans (le_of_eq ?_)
      field_simp
    refine (Finset.sum_le_sum fun j _ => hbound j).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · refine (norm_corrector_sq_le lam hlam hχ.le hφ (beta R) c).trans ?_
    rw [hcn]
    have h1 : ∑ n : Fin L, beta R n ^ 2 ≤ R := sum_beta_sq_le hR
    have h2 : a ^ 2 / (4 * (L * chiD lam)) * (4 * chiD lam * (L * ∑ n : Fin L, beta R n ^ 2))
        = a ^ 2 * ∑ n : Fin L, beta R n ^ 2 := by
      field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (sq_nonneg a)

end Kpz.Noise
