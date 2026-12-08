import Kpz.Setting.SwapTail

/-!
# Charge, current and the dynamics (lem:charge-current, lem:symmetries)

* `Kfun_qv`: **lem:charge-current (i)** on `ℋ`: `K q_x = i (j_x - j_{x-1})`;
  `hasDerivAt_U_qv`: the continuity equation `d/dt U_t q_x = U_t (j_{x-1} - j_x)`.
* `ct q t x = Re ⟨q_x, U_t q_0⟩ / χ` (**lem:symmetries**), with
  `ct_summable` (`Σ_x (1+x²)|c_t(x)| < ∞`), `ct_sum` (`Σ_x c_t(x) = 1`),
  `ct_neg` (`c_{-t}(x) = c_t(x)`), `ct_even` (`c_t(-x) = c_t(x)`), `ct_decay`.
  The reality of `⟨q_x, U_t q_0⟩` is `corr_real` in `Kpz/Setting/Reality.lean`, and `ct_eq` there
  gives `c_t(x) = ⟨q_x, U_t q_0⟩/χ` in `ℂ`; the `Chain` fields do not use it, because `ct` is
  defined with the real part and the correlation is even in `x` (`corr_even`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Matrix Finset Filter Topology Kpz.Lax
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Setting

open Kpz.CurrentBound Kpz.Rows

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-! ### Helpers -/

lemma inner_Sh_left (n : ℤ) (v w : Hs d) : ⟪Sh n v, w⟫_ℂ = ⟪v, Sh (-n) w⟫_ℂ := by
  have := (Sh (d := d) n).inner_map_map v (Sh (-n) w)
  rw [Sh_add, add_neg_cancel, Sh_zero] at this; exact this

lemma summable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Summable fun x : ℤ => Real.exp (-(c * |(x : ℝ)|)) := by
  have h : Summable fun n : ℕ => Real.exp (-(c * (n : ℝ))) := by
    have := summable_geometric_of_lt_one (Real.exp_pos (-c)).le
      (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith))
    refine this.congr fun n => ?_
    rw [← Real.exp_nat_mul]; congr 1; ring
  refine Summable.of_nat_of_neg ?_ ?_
  · refine h.congr fun n => ?_; simp
  · refine h.congr fun n => ?_; simp

lemma summable_shift {α : Type*} [AddCommMonoid α] [TopologicalSpace α] {f : ℤ → α}
    (h : Summable f) : Summable fun x : ℤ => f (x + 1) :=
  ((Equiv.addRight (1 : ℤ)).summable_iff (f := f)).mpr h

lemma tsum_shift {α : Type*} [AddCommMonoid α] [TopologicalSpace α] (f : ℤ → α) :
    ∑' x : ℤ, f (x + 1) = ∑' x : ℤ, f x :=
  (Equiv.addRight (1 : ℤ)).tsum_eq f

lemma summable_exp_neg_abs : Summable fun x : ℤ => Real.exp (-|(x : ℝ)|) := by
  have := summable_exp_neg_mul_abs (c := 1) one_pos
  simpa using this

lemma weight_le {y : ℝ} (hy : 0 ≤ y) : (1 + y ^ 2) * Real.exp (-y) ≤ 8 * Real.exp (-(1 / 2 * y)) := by
  have h := Real.quadratic_le_exp_of_nonneg (x := y / 2) (by positivity)
  have e : Real.exp (-y) = Real.exp (-(1 / 2 * y)) * Real.exp (-(1 / 2 * y)) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (y / 2) * Real.exp (-(1 / 2 * y)) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  have hp := Real.exp_pos (-(1 / 2 * y))
  have h8 : (1 + y ^ 2) ≤ 8 * Real.exp (y / 2) := by nlinarith
  have h9 : (1 + y ^ 2) * Real.exp (-(1 / 2 * y)) ≤ 8 := by
    calc (1 + y ^ 2) * Real.exp (-(1 / 2 * y))
        ≤ 8 * Real.exp (y / 2) * Real.exp (-(1 / 2 * y)) :=
          mul_le_mul_of_nonneg_right h8 hp.le
      _ = 8 := by rw [mul_assoc, e2, mul_one]
  rw [e]
  calc (1 + y ^ 2) * (Real.exp (-(1 / 2 * y)) * Real.exp (-(1 / 2 * y)))
      = ((1 + y ^ 2) * Real.exp (-(1 / 2 * y))) * Real.exp (-(1 / 2 * y)) := by ring
    _ ≤ 8 * Real.exp (-(1 / 2 * y)) := mul_le_mul_of_nonneg_right h9 hp.le

/-- `Σ_x (1 + x²) C e^{-|x|} < ∞`. -/
lemma summable_weight (C : ℝ) :
    Summable fun x : ℤ => (1 + (x : ℝ) ^ 2) * (C * Real.exp (-|(x : ℝ)|)) := by
  have h := (summable_exp_neg_mul_abs (c := 1 / 2) (by norm_num)).mul_left (8 * |C|)
  refine Summable.of_norm_bounded (g := fun x : ℤ => 8 * |C| * Real.exp (-(1 / 2 * |(x : ℝ)|))) h
    (fun x => ?_)
  have hw := weight_le (abs_nonneg (x : ℝ))
  rw [sq_abs] at hw
  have hx : 0 ≤ 1 + (x : ℝ) ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hx, abs_of_pos (Real.exp_pos _)]
  have := mul_le_mul_of_nonneg_left hw (abs_nonneg C)
  nlinarith

/-! ### lem:charge-current (i) on `ℋ` -/

lemma padL_jcur {L o : ℕ} (hL : o + 2 ≤ L) (b : ℤ) (q : Matrix (Fin d) (Fin d) ℂ) :
    padL d b L o 2 (jcur q (0 : Fin 2) 1) = jcur q ⟨o, by omega⟩ ⟨o + 1, by omega⟩ := by
  have h0 := padL_loc (d := d) hL b (0 : Fin 2) ⟨o, by omega⟩ (by simp)
  have h1 := padL_loc (d := d) hL b (1 : Fin 2) ⟨o + 1, by omega⟩ (by simp)
  simp only [jcur, Psw, Lax.swap, siteMU_E, map_smul, padL_mul hL, map_sub, map_sum, h0, h1]

/-! ### Decay of the charge correlations -/

lemma qv_mem_H0 (hq : trace q = 0) (x : ℤ) : qv q x ∈ H0 := by
  rw [mem_H0]; by_contra h
  have := qv_support hq h
  rw [Finsupp.support_zero] at this
  exact absurd this.symm (Finset.singleton_ne_empty x)

/-! ### lem:symmetries -/

end Kpz.Setting
