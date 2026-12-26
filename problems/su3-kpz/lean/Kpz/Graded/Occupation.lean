import Kpz.Graded.Size

/-!
# Occupation numbers and two successive colour replacements

The entry changing c to b through an intermediate colour a has a
diagonal factor. The sign in this factor accounts for the exclusion
of repeated odd colours.
-/

noncomputable section

open Matrix Finset Kpz.Rows Kpz.CurrentBound

namespace Kpz.Graded

variable {d : ℕ} (odd : Fin d → Prop) [DecidablePred odd] (s : ℕ)

lemma reg_product (b a c : Fin d) :
    (reg odd s).e b a * (reg odd s).e a c = (reg odd s).e b c + sg odd a a •
      ((reg odd s).e b c * (reg odd s).e a a - if c = a then (reg odd s).e b a else 0) := by
  let F := osc odd
  have h : F.e b a * F.e a c = F.e b c + sg odd a a •
      (F.e b c * F.e a a - if c = a then F.e b a else 0) := by
    rw [F.e_mul b a a c, F.e_mul b c a a, ite_eq_left rfl, add_sub_cancel_left, F.c_c c a,
      mul_smul_comm, smul_smul (sg odd c a), sg_sq, one_smul]
  have hg := congrArg (mat odd s) h
  rwa [mat_mul _ (shift_e odd a c s), mat_add, mat_smul, mat_sub, mat_mul _ (shift_e odd a a s),
    mat_ite] at hg

theorem reg_product_sum (b c : Fin d) :
    ∑ a, (reg odd s).e b a * (reg odd s).e a c =
      ((s + d : ℂ) - sg odd c c) • (reg odd s).e b c -
        (2 : ℂ) • ((reg odd s).e b c * total odd s (oddP odd)) := by
  simp only [reg_product, smul_sub, sum_add_distrib, sum_sub_distrib, sum_const,
    card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, ← mul_smul_comm, ← Finset.mul_sum]
  have e : ∑ a, sg odd a a • (reg odd s).e a a =
      (s : ℂ) • 1 - (2 : ℂ) • total odd s (oddP odd) := by
    simpa only [ent_exchM] using sum_exchM (odd := odd) s
  rw [e, mul_sub, mul_smul_comm, mul_smul_comm, Matrix.mul_one, sum_eq_single c]
  · rw [ite_eq_left rfl]
    module
  · intro a _ ha; rw [ite_eq_right (Ne.symm ha), smul_zero]
  · simp

lemma count_le (a : Fin d) (x : Sec odd s) : cnt odd a x.1 ≤ s := by
  refine le_trans ?_ (sum_cnt odd x).le
  exact Finset.single_le_sum (f := fun i => cnt odd i x.1) (fun _ _ => Nat.zero_le _) (mem_univ a)

lemma count_odd_le {a : Fin d} (ha : odd a) (x : Sec odd s) : cnt odd a x.1 ≤ 1 := by
  simp [cnt, ha]; split <;> decide

lemma hn_hs {α : Type} [Fintype α] [DecidableEq α] (A : Matrix α α ℂ) :
    hn A ^ 2 = hs A := by rw [hn_sq, trace_star_self, Complex.ofReal_re]

private lemma reg_diag_le (a b : Fin d) (x : Sec odd s) :
    (((reg odd s).e b a * (reg odd s).e a b) x x).re ≤
      (cnt odd b x.1 : ℝ) * (1 + cnt odd a x.1) := by
  rw [reg_product, reg_e_self, reg_e_self, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, diagonal_mul, diagonal_apply_eq, diagonal_apply_eq, smul_eq_mul]
  by_cases he : b = a
  · subst b
    rw [ite_eq_left rfl, reg_e_self, diagonal_apply_eq]
    by_cases ha : odd a
    · have h := count_odd_le odd s ha x
      interval_cases e : cnt odd a x.1 <;> norm_num [sg, ha, e]
    · simp [sg, ha]; nlinarith
  · rw [ite_eq_right he, Matrix.zero_apply, sub_zero]
    by_cases ha : odd a
    · simp [sg, ha]; nlinarith [(Nat.cast_nonneg (α := ℝ) (cnt odd a x.1)),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) (cnt odd a x.1)) (Nat.cast_nonneg (cnt odd b x.1))]
    · simp [sg, ha]; nlinarith

theorem reg_hs_le (a b : Fin d) (hs₁ : 1 ≤ s) :
    hs ((reg odd s).e a b) ≤ Fintype.card (Sec odd s) *
      (if odd a ∨ odd b then 2 * (s : ℝ) else 2 * (s : ℝ)^2) := by
  have h : (1 : ℝ) ≤ s := by exact_mod_cast hs₁
  rw [← hn_hs, hn_sq, reg_star, Matrix.trace, Complex.re_sum]
  refine (Finset.sum_le_card_nsmul _ _ _ fun x _ => ?_).trans (by
    rw [card_univ, nsmul_eq_mul])
  refine (reg_diag_le odd s a b x).trans ?_
  have ha : (cnt odd a x.1 : ℝ) ≤ s := by exact_mod_cast count_le odd s a x
  have hb : (cnt odd b x.1 : ℝ) ≤ s := by exact_mod_cast count_le odd s b x
  split_ifs with ho
  · rcases ho with ho|ho
    · have ha' : (cnt odd a x.1 : ℝ) ≤ 1 := by exact_mod_cast count_odd_le odd s ho x
      calc _ ≤ (s : ℝ) * (1+1) := by gcongr
        _ = _ := by ring
    · have hb' : (cnt odd b x.1 : ℝ) ≤ 1 := by exact_mod_cast count_odd_le odd s ho x
      calc _ ≤ (1 : ℝ) * (1+s) := by gcongr
        _ ≤ _ := by linarith
  · calc _ ≤ (s : ℝ) * (1+s) := by gcongr
      _ ≤ _ := by nlinarith

end Kpz.Graded
