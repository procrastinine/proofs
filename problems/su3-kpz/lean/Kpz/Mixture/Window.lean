import Kpz.Mixture.SpinHalfLaw

/-!
# Small transfers for mixtures of uniform laws

The lower bound of cor:small-transfer for a transfer `J` whose law is a mixture
`Σ_j w_j · uniform{-j, …, j}` (`LadderLaw`).  With `U` uniform on `[-1/2, 1/2]` independent of `J`,
`Y = J + U` is a mixture of the uniform laws on `[-r_j, r_j]`, `r_j = j + 1/2`, so
`P(|Y| ≤ x) = Σ_j w_j min(1, x/r_j)` and `E Y² = E J² + 1/12 = Σ_j w_j r_j²/3`.  The argument of
the manuscript (Chebyshev's inequality at `x₀ = √(3 E Y²)` and concavity) is carried out for these
finite sums:

* `LadderLaw.window`: `P(|J| ≤ m + 1/2) ≥ (2/3) min(1, m / √(3 (E J² + 1/12)))` for `m ≥ 0`;
* `LadderLaw.zero`: `P(J = 0) ≥ (2/9) min(1, 1 / √(3 (E J² + 1/12)))`.
-/
noncomputable section
open Matrix Finset MeasureTheory
namespace Kpz.Mixture
open Kpz.Lax Kpz.Experiment

/-! ### Scalar inequalities -/

/-- Chebyshev's inequality for the uniform law on `[-r, r]`: `P(|U_r| > x) ≤ r²/(3x²)`. -/
lemma one_sub_le_min {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    1 - r ^ 2 / (3 * x ^ 2) ≤ min 1 (x / r) := by
  refine le_min (sub_le_self _ (by positivity)) ?_
  rw [sub_le_iff_le_add, div_add_div _ _ hr.ne' (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg (r - x)) (by linarith : (0 : ℝ) ≤ r + 2 * x), pow_pos hx 3]

/-- Concavity of `x ↦ min(1, x/r)`. -/
lemma min_mul_min_le {m r x : ℝ} (hm : 0 ≤ m) (hr : 0 < r) (hx : 0 < x) :
    min 1 (m / x) * min 1 (x / r) ≤ min 1 (m / r) := by
  have ha : 0 ≤ min 1 (m / x) := le_min zero_le_one (by positivity)
  have hb : 0 ≤ min 1 (x / r) := le_min zero_le_one (by positivity)
  refine le_min (mul_le_one₀ (min_le_left _ _) hb (min_le_left _ _)) ?_
  calc min 1 (m / x) * min 1 (x / r) ≤ m / x * (x / r) :=
        mul_le_mul (min_le_right _ _) (min_le_right _ _) hb (by positivity)
    _ = m / r := by field_simp

/-- The core estimate: Chebyshev at `x₀ = √(3σ²)` and concavity, for a finite mixture. -/
lemma mixture_core {n : ℕ} {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j ∈ range (n + 1), w j = 1)
    {M : ℝ} (hM : M = ∑ j ∈ range (n + 1), w j * ((j : ℝ) * (j + 1) / 3)) {m : ℝ} (hm : 0 ≤ m) :
    2 / 3 * min 1 (m / Real.sqrt (3 * (M + 1 / 12))) ≤
      ∑ j ∈ range (n + 1), w j * min 1 (m / ((j : ℝ) + 1 / 2)) := by
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (by positivity)
  set x := Real.sqrt (3 * (M + 1 / 12)) with hx
  have hpos : 0 < 3 * (M + 1 / 12) := by linarith
  have hx0 : 0 < x := Real.sqrt_pos.2 hpos
  have hxx : x ^ 2 = 3 * (M + 1 / 12) := Real.sq_sqrt hpos.le
  have hsq : ∑ j ∈ range (n + 1), w j * ((j : ℝ) + 1 / 2) ^ 2 = x ^ 2 := by
    have e : ∀ j : ℕ, w j * ((j : ℝ) + 1 / 2) ^ 2 =
        3 * (w j * ((j : ℝ) * (j + 1) / 3)) + 1 / 4 * w j := fun j => by ring
    simp only [e]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum, ← hM, hxx]
    ring
  have ha : 0 ≤ min 1 (m / x) := le_min zero_le_one (by positivity)
  calc 2 / 3 * min 1 (m / x)
      = ∑ j ∈ range (n + 1), w j * (min 1 (m / x) * (1 - ((j : ℝ) + 1 / 2) ^ 2 / (3 * x ^ 2))) := by
        have e : ∀ j : ℕ, w j * (min 1 (m / x) * (1 - ((j : ℝ) + 1 / 2) ^ 2 / (3 * x ^ 2))) =
            min 1 (m / x) * w j - min 1 (m / x) / (3 * x ^ 2) * (w j * ((j : ℝ) + 1 / 2) ^ 2) :=
          fun j => by ring
        simp only [e]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum, hsq]
        field_simp
        ring
    _ ≤ ∑ j ∈ range (n + 1), w j * min 1 (m / ((j : ℝ) + 1 / 2)) := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw j)
        have hr : (0 : ℝ) < (j : ℝ) + 1 / 2 := by positivity
        exact (mul_le_mul_of_nonneg_left (one_sub_le_min hr hx0) ha).trans
          (min_mul_min_le hm hr hx0)

/-! ### The uniform law on `{-j, …, j}` -/

lemma sum_Icc_symm_const (j : ℕ) (c : ℝ) : ∑ _k ∈ Finset.Icc (-(j : ℤ)) j, c = (2 * (j : ℝ) + 1) * c := by
  rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
  have e : ((j : ℤ) + 1 - -(j : ℤ)).toNat = 2 * j + 1 := by omega
  rw [e]
  push_cast
  ring

/-- `P(|k| ≤ m + 1/2) ≥ min(1, m/(j + 1/2))` for `k` uniform on `{-j, …, j}`. -/
lemma uniform_window (j : ℕ) {m : ℝ} (hm : 0 ≤ m) :
    min 1 (m / ((j : ℝ) + 1 / 2)) ≤ ∑ k ∈ Finset.Icc (-(j : ℤ)) j,
      1 / (2 * (j : ℝ) + 1) * {x : ℝ | |x| ≤ m + 1 / 2}.indicator (fun _ => (1 : ℝ)) (k : ℝ) := by
  set N := ⌊m + 1 / 2⌋₊ with hN
  have hN1 : (N : ℝ) ≤ m + 1 / 2 := Nat.floor_le (by linarith)
  have hN2 : m + 1 / 2 < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hj : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
  set N' := min N j with hN'
  have hsub : Finset.Icc (-(N' : ℤ)) N' ⊆ Finset.Icc (-(j : ℤ)) j := by
    have : N' ≤ j := min_le_right _ _
    exact Finset.Icc_subset_Icc (by omega) (by omega)
  have hind : ∀ k ∈ Finset.Icc (-(N' : ℤ)) N',
      1 / (2 * (j : ℝ) + 1) * {x : ℝ | |x| ≤ m + 1 / 2}.indicator (fun _ => (1 : ℝ)) (k : ℝ) =
        1 / (2 * (j : ℝ) + 1) := by
    intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hk
    have hk' : |(k : ℝ)| ≤ (N' : ℝ) := by
      rw [abs_le]
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    have hN'' : (N' : ℝ) ≤ N := by exact_mod_cast min_le_left N j
    rw [Set.indicator_of_mem (show (k : ℝ) ∈ {x : ℝ | |x| ≤ m + 1 / 2} from by
      rw [Set.mem_setOf_eq]; linarith), mul_one]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
    mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
  rw [Finset.sum_congr rfl hind, sum_Icc_symm_const]
  rcases le_total j N with h | h
  · have e : N' = j := min_eq_right h
    rw [e]
    refine (min_le_left _ _).trans (le_of_eq ?_)
    field_simp
  · have e : N' = N := min_eq_left h
    rw [e]
    refine (min_le_right _ _).trans ?_
    rw [show (j : ℝ) + 1 / 2 = (2 * (j : ℝ) + 1) / 2 by ring, div_div_eq_mul_div,
      mul_one_div]
    exact div_le_div_of_nonneg_right (by linarith) hj.le

/-- The second moment `j(j+1)/3` of the uniform law on `{-j, …, j}`. -/
lemma uniform_second (j : ℕ) :
    ∑ k ∈ Finset.Icc (-(j : ℤ)) j, 1 / (2 * (j : ℝ) + 1) * ((k : ℝ)) ^ 2 =
      (j : ℝ) * (j + 1) / 3 := by
  have h : ∀ j : ℕ, ∑ k ∈ Finset.Icc (-(j : ℤ)) j, ((k : ℝ)) ^ 2 =
      (j : ℝ) * (j + 1) * (2 * j + 1) / 3 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have e := sum_Icc_symm_succ (fun k : ℤ => ((k : ℝ)) ^ 2) j
      rw [Nat.cast_succ, e, ih]
      push_cast
      ring
  rw [← Finset.mul_sum, h]
  have hj : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- `P(k = 0) = 1/(2j+1)` for `k` uniform on `{-j, …, j}`. -/
lemma uniform_zero (j : ℕ) :
    ∑ k ∈ Finset.Icc (-(j : ℤ)) j,
      1 / (2 * (j : ℝ) + 1) * ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) (k : ℝ) =
        1 / (2 * (j : ℝ) + 1) := by
  rw [Finset.sum_eq_single (0 : ℤ)]
  · simp
  · intro k _ hk
    rw [Set.indicator_of_notMem (by
      rw [Set.mem_singleton_iff]; exact_mod_cast hk), mul_zero]
  · intro h
    exact absurd (Finset.mem_Icc.2 ⟨by omega, by omega⟩) h

/-! ### Laws with the ladder property -/

section General
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

lemma twoLaw_real (V : Matrix ι ι ℂ) (Q : ι → ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    (twoLaw V Q).real S = ∑ x, ∑ y, twoWeight V x y *
      S.indicator (fun _ => (1 : ℝ)) (Q x - Q y) := by
  rw [Measure.real, twoLaw_apply V Q hS, ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (twoWeight_nonneg V x y) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

variable {W : Matrix ι ι ℂ} {Q : ι → ℝ} {n : ℕ}

/-- The second moment of the transfer in terms of the mixture weights. -/
theorem LadderLaw.second (h : LadderLaw W Q n) :
    ∫ x, x ^ 2 ∂twoLaw W Q =
      ∑ j ∈ range (n + 1), mixWeight W Q j * ((j : ℝ) * (j + 1) / 3) := by
  rw [integral_twoLaw]
  simp only [smul_eq_mul]
  rw [h.mixture_sum (fun x => x ^ 2)]
  exact Finset.sum_congr rfl fun j _ => by rw [uniform_second]

/-- **Small transfers** (the inequality of cor:small-transfer, with `1/2` and `1/12` in
place of `R_d` and `v_d`): if the law of `J` is a mixture of uniform laws on `{-j, …, j}`, then for
`m ≥ 0`, `P(|J| ≤ m + 1/2) ≥ (2/3) min(1, m / √(3 (E J² + 1/12)))`. -/
theorem LadderLaw.window (h : LadderLaw W Q n) (hWu : Wᴴ * W = 1) {m : ℝ} (hm : 0 ≤ m) :
    2 / 3 * min 1 (m / Real.sqrt (3 * (∫ x, x ^ 2 ∂twoLaw W Q + 1 / 12))) ≤
      (twoLaw W Q).real {x : ℝ | |x| ≤ m + 1 / 2} := by
  have hS : MeasurableSet {x : ℝ | |x| ≤ m + 1 / 2} :=
    measurableSet_le measurable_id.abs measurable_const
  rw [twoLaw_real W Q hS, h.mixture_sum ({x : ℝ | |x| ≤ m + 1 / 2}.indicator fun _ => (1 : ℝ))]
  refine (mixture_core h.mixWeight_nonneg (h.mixWeight_sum hWu) h.second hm).trans ?_
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (uniform_window j hm) (h.mixWeight_nonneg j)

/-- Under the same hypothesis, `P(J = 0) ≥ (2/9) min(1, 1 / √(3 (E J² + 1/12)))`. -/
theorem LadderLaw.zero (h : LadderLaw W Q n) (hWu : Wᴴ * W = 1) :
    2 / 9 * min 1 (1 / Real.sqrt (3 * (∫ x, x ^ 2 ∂twoLaw W Q + 1 / 12))) ≤
      (twoLaw W Q).real {0} := by
  rw [twoLaw_real W Q (measurableSet_singleton 0),
    h.mixture_sum (({0} : Set ℝ).indicator fun _ => (1 : ℝ))]
  have h1 := mixture_core h.mixWeight_nonneg (h.mixWeight_sum hWu) h.second zero_le_one
  have h2 : ∑ j ∈ range (n + 1), mixWeight W Q j * min 1 (1 / ((j : ℝ) + 1 / 2)) ≤
      3 * ∑ j ∈ range (n + 1), mixWeight W Q j *
        ∑ k ∈ Finset.Icc (-(j : ℤ)) j,
          1 / (2 * (j : ℝ) + 1) * ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) (k : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [uniform_zero, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ?_) (h.mixWeight_nonneg j)
    have hj : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
    rw [show (j : ℝ) + 1 / 2 = (2 * (j : ℝ) + 1) / 2 by ring, one_div_div, mul_one_div]
    exact div_le_div_of_nonneg_right (by norm_num) hj.le
  linarith

end General

end Kpz.Mixture
