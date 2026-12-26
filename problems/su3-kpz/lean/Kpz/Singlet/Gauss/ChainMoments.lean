import Kpz.Singlet.Gauss.MarkovCLT

/-!
# Moments of every order for the colour chain

The alternating sum `S_M = Σ_{i<M} ± q(η_i)` along the stationary colour chain is sub-Gaussian:
`E e^{μ S_M} ≤ e^{9 μ² Q² M + 2|μ|Q}` when `|q| ≤ Q` and `Σ_a q_a = 0` (`cER_exp_le`). Hence
`E S_M^{2k} ≤ C_k Q^{2k} (M+1)^k` for every `k` (`cER_pow_le`).

Since `Pq = -r₀ q`, the sum plus a multiple of the charge of the last colour is a martingale with bounded
increments. The exponential bound follows by induction on `M` from `e^x ≤ x + e^{x²}`.
-/

noncomputable section

open Finset Matrix

namespace Kpz.Singlet.Colour

open Kpz.Singlet.Branch (rr rr_nonneg rr_le_half chi chi_nonneg)

variable {d : ℕ}

lemma exp_le_add_exp_sq (x : ℝ) : Real.exp x ≤ x + Real.exp (x ^ 2) := by
  have h2 := Real.add_one_le_exp (x ^ 2)
  rcases le_or_gt |x| 1 with h | h
  · have h1 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le h)).2
    linarith
  · rcases lt_abs.1 h with h1 | h1
    · have : Real.exp x ≤ Real.exp (x ^ 2) := Real.exp_le_exp.2 (by nlinarith)
      linarith
    · have : Real.exp x ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      nlinarith

/-- `Pq = -r₀ q` for a charge with `Σ_a q_a = 0`. -/
lemma sum_tr_mul (q : Fin d → ℝ) (hq : ∑ a, q a = 0) (a : Fin d) : ∑ b, tr a b * q b = -(rr d * q a) := by
  have e : ∀ b, tr a b * q b = rr d * q b - (if a = b then rr d * q b else 0) := fun b => by
    unfold tr; split_ifs <;> ring
  simp only [e]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hq, mul_zero, zero_sub, Finset.sum_ite_eq, ite_eq_left (mem_univ a)]

/-- One step of the chain. -/
lemma sum_tr_exp_le (hd : 3 ≤ d) (q : Fin d → ℝ) (hq : ∑ a, q a = 0) {Q : ℝ} (hQ : ∀ a, |q a| ≤ Q) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hβ : β = rr d * (1 + β)) (ε : ℝ) (a : Fin d) :
    ∑ b, tr a b * Real.exp ((1 + β) * ε * q b) ≤ Real.exp (-(β * ε * q a) + 9 * ε ^ 2 * Q ^ 2) := by
  have hd2 : 2 ≤ d := by omega
  have hQ0 : 0 ≤ Q := (abs_nonneg _).trans (hQ a)
  have key : ∀ b, tr a b * Real.exp ((1 + β) * ε * q b) ≤ Real.exp (-(β * ε * q a)) *
      (tr a b * ((1 + β) * ε * q b + β * ε * q a) + tr a b * Real.exp (9 * ε ^ 2 * Q ^ 2)) := fun b => by
    obtain ⟨x, hx⟩ : ∃ x, x = (1 + β) * ε * q b + β * ε * q a := ⟨_, rfl⟩
    have h1 := exp_le_add_exp_sq x
    have h2 : x ^ 2 ≤ 9 * ε ^ 2 * Q ^ 2 := by
      have h3 : |x| ≤ 3 * (|ε| * Q) := by
        rw [hx]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hβ0, abs_of_nonneg (by linarith : 0 ≤ 1 + β)]
        have a1 : |ε| * |q b| ≤ |ε| * Q := mul_le_mul_of_nonneg_left (hQ b) (abs_nonneg _)
        have a2 : |ε| * |q a| ≤ |ε| * Q := mul_le_mul_of_nonneg_left (hQ a) (abs_nonneg _)
        have a3 : 0 ≤ |ε| * |q b| := by positivity
        have a4 : 0 ≤ |ε| * |q a| := by positivity
        nlinarith
      have h4 := pow_le_pow_left₀ (abs_nonneg x) h3 2
      rw [sq_abs] at h4
      calc x ^ 2 ≤ (3 * (|ε| * Q)) ^ 2 := h4
        _ = 9 * |ε| ^ 2 * Q ^ 2 := by ring
        _ = _ := by rw [sq_abs]
    have h5 : Real.exp x ≤ x + Real.exp (9 * ε ^ 2 * Q ^ 2) :=
      h1.trans (add_le_add_right (Real.exp_le_exp.2 h2) x)
    have h6 : Real.exp ((1 + β) * ε * q b) = Real.exp (-(β * ε * q a)) * Real.exp x := by
      rw [← Real.exp_add, hx]; congr 1; ring
    rw [h6, ← hx, ← mul_add, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (tr_nonneg hd2 a b)) (Real.exp_nonneg _)
  refine (Finset.sum_le_sum fun b _ => key b).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, sum_tr hd2, one_mul]
  have h7 : ∑ b, tr a b * ((1 + β) * ε * q b + β * ε * q a) = 0 := by
    have e : ∀ b, tr a b * ((1 + β) * ε * q b + β * ε * q a) =
        (1 + β) * ε * (tr a b * q b) + β * ε * q a * tr a b := fun b => by ring
    simp only [e]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_tr_mul q hq, sum_tr hd2]
    linear_combination ε * q a * hβ
  rw [h7, zero_add, ← Real.exp_add]

/-- The alternating sum with an amplitude `ε` that starts with the sign `+`. -/
def altS (q : Fin d → ℝ) (ε : ℝ) (M : ℕ) (c : Fin M → Fin d) : ℝ := ∑ i : Fin M, ε * (-1) ^ (i : ℕ) * q (c i)

lemma altS_cons (q : Fin d → ℝ) (ε : ℝ) (M : ℕ) (b : Fin d) (c : Fin M → Fin d) :
    altS q ε (M + 1) (Fin.cons b c) = ε * q b + altS q (-ε) M c := by
  unfold altS
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring

/-- The exponential moments of the alternating sum, given the colour before the chain. -/
lemma sum_cw_exp_le (hd : 3 ≤ d) (q : Fin d → ℝ) (hq : ∑ a, q a = 0) {Q : ℝ} (hQ : ∀ a, |q a| ≤ Q) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hβ : β = rr d * (1 + β)) (M : ℕ) : ∀ (ε : ℝ) (a : Fin d),
    ∑ c : Fin M → Fin d, cw M a c * Real.exp (altS q ε M c) ≤
      Real.exp (-(β * ε * q a) + 9 * ε ^ 2 * Q ^ 2 * M + |ε| * Q) := by
  have hd2 : 2 ≤ d := by omega
  induction M with
  | zero =>
    intro ε a
    have h1 : -(β * ε * q a) ≥ -(|ε| * Q) := by
      have h2 : |β * ε * q a| ≤ |ε| * Q := by
        rw [abs_mul, abs_mul, abs_of_nonneg hβ0]
        have a2 : |ε| * |q a| ≤ |ε| * Q := mul_le_mul_of_nonneg_left (hQ a) (abs_nonneg _)
        have a4 : 0 ≤ |ε| * |q a| := by positivity
        nlinarith
      linarith [(abs_le.1 h2).2]
    simp only [cw, altS, Finset.univ_eq_empty, Finset.sum_empty, Real.exp_zero, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero, one_smul, Nat.cast_zero, mul_zero, add_zero]
    refine Real.one_le_exp ?_
    linarith
  | succ M ih =>
    intro ε a
    rw [← (Fin.consEquiv fun _ : Fin (M + 1) => Fin d).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, cw, Fin.cons_zero, Fin.tail_cons, altS_cons]
    have h1 : ∀ b, ∑ c : Fin M → Fin d, tr a b * cw M b c * Real.exp (ε * q b + altS q (-ε) M c) ≤
        Real.exp (9 * ε ^ 2 * Q ^ 2 * M + |ε| * Q) * (tr a b * Real.exp ((1 + β) * ε * q b)) := fun b => by
      have h2 := ih (-ε) b
      have e : ∀ c : Fin M → Fin d, tr a b * cw M b c * Real.exp (ε * q b + altS q (-ε) M c) =
          tr a b * Real.exp (ε * q b) * (cw M b c * Real.exp (altS q (-ε) M c)) := fun c => by
        rw [Real.exp_add]; ring
      simp only [e]
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left h2 (mul_nonneg (tr_nonneg hd2 a b) (Real.exp_nonneg _))).trans (le_of_eq ?_)
      rw [mul_assoc, ← Real.exp_add, mul_left_comm (Real.exp _), ← Real.exp_add, abs_neg]
      congr 2; ring
    refine (Finset.sum_le_sum fun b _ => h1 b).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_tr_exp_le hd q hq hQ hβ0 hβ1 hβ ε a) (Real.exp_nonneg _)).trans
      (le_of_eq ?_)
    rw [← Real.exp_add]
    congr 1; push_cast; ring

theorem Sm_eq_altS (q : Fin d → ℝ) (μ : ℝ) (M : ℕ) (c : Fin M → Fin d) : μ * Sm q M c = altS q (-μ) M c := by
  unfold Sm altS sg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring

/-- **The alternating sum along the colour chain is sub-Gaussian.** -/
theorem cER_exp_le (hd : 3 ≤ d) (q : Fin d → ℝ) (hq : ∑ a, q a = 0) {Q : ℝ} (hQ : ∀ a, |q a| ≤ Q) (μ : ℝ) (M : ℕ) :
    cER M (fun c => Real.exp (μ * Sm q M c)) ≤ Real.exp (9 * μ ^ 2 * Q ^ 2 * M + 2 * |μ| * Q) := by
  have hd0 : (0 : ℝ) < d := by positivity
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 1 / ((d : ℝ) - 2) := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := by rw [hβ]; exact div_nonneg zero_le_one (by linarith)
  have hβ1 : β ≤ 1 := by rw [hβ, div_le_one (by linarith)]; linarith
  have hβ2 : β = rr d * (1 + β) := by
    rw [hβ, rr]
    have h1 : (d : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (d : ℝ) - 2 ≠ 0 := by linarith
    field_simp; ring
  unfold cER
  simp only [Sm_eq_altS]
  have h4 : ∀ a, ∑ c : Fin M → Fin d, cw M a c * Real.exp (altS q (-μ) M c) ≤
      Real.exp (9 * μ ^ 2 * Q ^ 2 * M + 2 * |μ| * Q) := fun a => by
    refine (sum_cw_exp_le hd q hq hQ hβ0 hβ1 hβ2 M (-μ) a).trans (Real.exp_le_exp.2 ?_)
    have h2 : |β * μ * q a| ≤ |μ| * Q := by
      rw [abs_mul, abs_mul, abs_of_nonneg hβ0]
      have a2 : |μ| * |q a| ≤ |μ| * Q := mul_le_mul_of_nonneg_left (hQ a) (abs_nonneg _)
      have a4 : 0 ≤ |μ| * |q a| := by positivity
      nlinarith
    rw [abs_neg, neg_sq]
    linarith [(abs_le.1 h2).2, (abs_le.1 h2).1]
  calc 1 / (d : ℝ) * ∑ a, ∑ c : Fin M → Fin d, cw M a c * Real.exp (altS q (-μ) M c)
      ≤ 1 / (d : ℝ) * ∑ _a : Fin d, Real.exp (9 * μ ^ 2 * Q ^ 2 * M + 2 * |μ| * Q) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => h4 a) (by positivity)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

/-- **Moments of every order**: `E S_M^{2k} ≤ 2 (2k)! e^{11} Q^{2k} (M+1)^k`. -/
theorem cER_pow_le (hd : 3 ≤ d) (q : Fin d → ℝ) (hq : ∑ a, q a = 0) {Q : ℝ} (hQ0 : 0 < Q) (hQ : ∀ a, |q a| ≤ Q)
    (k M : ℕ) :
    cER M (fun c => Sm q M c ^ (2 * k)) ≤ 2 * (2 * k).factorial * Real.exp 11 * Q ^ (2 * k) * ((M : ℝ) + 1) ^ k := by
  have hd2 : 2 ≤ d := by omega
  have hM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (Q * √((M : ℝ) + 1))⁻¹ := ⟨_, rfl⟩
  have hs := Real.sq_sqrt hM.le
  have hs0 : 0 < √((M : ℝ) + 1) := Real.sqrt_pos.2 hM
  have hs1 : 1 ≤ √((M : ℝ) + 1) := Real.one_le_sqrt.2 (by linarith [Nat.cast_nonneg (α := ℝ) M])
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  have hpt : ∀ x : ℝ, x ^ (2 * k) ≤ (2 * k).factorial * (Q ^ (2 * k) * ((M : ℝ) + 1) ^ k) *
      (Real.exp (μ * x) + Real.exp (-μ * x)) := fun x => by
    have h1 := Real.pow_div_factorial_le_exp (|μ * x|) (abs_nonneg _) (2 * k)
    rw [div_le_iff₀ (by positivity), pow_mul, sq_abs, ← pow_mul] at h1
    have h2 : Real.exp |μ * x| ≤ Real.exp (μ * x) + Real.exp (-μ * x) := by
      rcases abs_choice (μ * x) with h | h <;> rw [h]
      · linarith [Real.exp_pos (-μ * x)]
      · rw [← neg_mul]; linarith [Real.exp_pos (μ * x)]
    have h3 : x ^ (2 * k) = (Q ^ (2 * k) * ((M : ℝ) + 1) ^ k) * (μ * x) ^ (2 * k) := by
      rw [mul_pow, hμ, inv_pow, mul_pow, pow_mul (√_), hs]
      field_simp
    rw [h3]
    have h4 : (0 : ℝ) ≤ Q ^ (2 * k) * ((M : ℝ) + 1) ^ k := by positivity
    have h5 : (μ * x) ^ (2 * k) ≤ (Real.exp (μ * x) + Real.exp (-μ * x)) * (2 * k).factorial :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    calc _ ≤ (Q ^ (2 * k) * ((M : ℝ) + 1) ^ k) * ((Real.exp (μ * x) + Real.exp (-μ * x)) * (2 * k).factorial) :=
          mul_le_mul_of_nonneg_left h5 h4
      _ = _ := by ring
  have hexp : ∀ ν : ℝ, |ν| = μ → cER M (fun c => Real.exp (ν * Sm q M c)) ≤ Real.exp 11 := fun ν hν => by
    refine (cER_exp_le hd q hq hQ ν M).trans (Real.exp_le_exp.2 ?_)
    rw [← sq_abs, hν]
    have h1 : μ * Q ≤ 1 := by
      rw [hμ, mul_inv, mul_right_comm, inv_mul_cancel₀ hQ0.ne', one_mul]
      exact inv_le_one_of_one_le₀ hs1
    have h2 : μ ^ 2 * Q ^ 2 * M ≤ 1 := by
      rw [hμ, inv_pow, mul_pow, hs]
      rw [show (Q ^ 2 * ((M : ℝ) + 1))⁻¹ * Q ^ 2 * M = M / (M + 1) by field_simp, div_le_one hM]
      linarith
    nlinarith
  refine (cER_mono hd2 M fun c => hpt (Sm q M c)).trans ?_
  rw [cER_smul, cER_add]
  have h1 := hexp μ (abs_of_pos hμ0)
  have h2 := hexp (-μ) (by rw [abs_neg, abs_of_pos hμ0])
  calc _ ≤ (2 * k).factorial * (Q ^ (2 * k) * ((M : ℝ) + 1) ^ k) * (Real.exp 11 + Real.exp 11) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
    _ = _ := by ring

end Kpz.Singlet.Colour
