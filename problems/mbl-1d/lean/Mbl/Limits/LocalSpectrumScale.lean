module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Selecting an almost conserved observable for every time

Suppose the rate of change at scale n costs n² exp(−g n) and the
squared norm costs n log(2n) exp(η g n). Rounding a logarithmic scale
upwards gives the stated power of time with explicit logarithmic
corrections. A fixed additive shift absorbs the constants.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open Filter
open scoped Topology

namespace Slow

/-- This quantity equals log(e T) for positive observation times. -/
def height (T : ℝ) := 1 + Real.log T

/-- Reciprocal of the weight at frequency resolution 1/T. -/
def loss (η T : ℝ) := T ^ η * height T ^ (1 + 2 * η) * Real.log (2 * height T)

variable {T η g C : ℝ}

lemma height_one (hT : 1 ≤ T) : 1 ≤ height T := by
  unfold height
  exact le_add_of_nonneg_right (Real.log_nonneg hT)

lemma height_pos (hT : 1 ≤ T) : 0 < height T := zero_lt_one.trans_le (height_one hT)

lemma log_height_pos (hT : 1 ≤ T) : 0 < Real.log (2 * height T) :=
  Real.log_pos (by linarith [height_one hT])

lemma loss_pos (η : ℝ) (hT : 1 ≤ T) : 0 < loss η T :=
  mul_pos (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hT) _)
    (Real.rpow_pos_of_pos (height_pos hT) _)) (log_height_pos hT)

private lemma offset (hg : 0 < g) (hC : 0 < C) (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ 1 + 3/g ≤ (N : ℝ) ∧
      C * (2 * (N : ℝ))^2 ≤ Real.exp (g*N) := by
  have h := (isLittleO_pow_exp_pos_mul_atTop 2 hg).bound
    (show 0 < (4*C)⁻¹ by positivity)
  obtain ⟨N,hN,hl,he⟩ := ((eventually_ge_atTop N₀).and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 + 3/g))).and
      (tendsto_natCast_atTop_atTop.eventually h))).exists
  refine ⟨N,hN,hl,?_⟩
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (N : ℝ)),
    abs_of_pos (Real.exp_pos _)] at he
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)] at he
  linarith

private lemma ceil_scale (hg : 0 < g) (hT : 1 ≤ T) {N : ℕ}
    (hN : 1 + 3/g ≤ (N : ℝ)) :
    ∃ n : ℕ, N ≤ n ∧ (n : ℝ) ≤ 2 * N * height T ∧
      g*N + (Real.log T + 2 * Real.log (height T)) ≤ g*n ∧
      g*n ≤ g*(N+1) + (Real.log T + 2 * Real.log (height T)) := by
  let a := Real.log T + 2 * Real.log (height T)
  have ha : 0 ≤ a := add_nonneg (Real.log_nonneg hT)
    (mul_nonneg (by norm_num) (Real.log_nonneg (height_one hT)))
  have hb : a ≤ 3 * height T := by
    have he : Real.log T = height T - 1 := by unfold height; ring
    unfold a
    linarith [Real.log_le_sub_one_of_pos (height_pos hT)]
  let n := N + ⌈a/g⌉₊
  have hm : (⌈a/g⌉₊ : ℝ) ≤ a/g + 1 := (Nat.ceil_lt_add_one (div_nonneg ha hg.le)).le
  refine ⟨n,Nat.le_add_right _ _,?_,?_,?_⟩
  · have hk : (⌈a/g⌉₊ : ℝ) ≤ (1 + 3/g) * height T := by
      have hd := div_le_div_of_nonneg_right hb hg.le
      rw [show 3 * height T / g = 3 / g * height T by ring] at hd
      linarith [height_one hT]
    unfold n
    rw [Nat.cast_add]
    linarith [mul_le_mul_of_nonneg_right hN (height_pos hT).le,
      mul_le_mul_of_nonneg_left (height_one hT) (Nat.cast_nonneg (α := ℝ) N)]
  · have hl := (div_le_iff₀ hg).mp (Nat.le_ceil (a/g))
    unfold n
    rw [Nat.cast_add]
    change g * N + a ≤ _
    linarith
  · have hu := (le_div_iff₀ hg).mp (show (⌈a/g⌉₊ : ℝ) - 1 ≤ a/g by linarith)
    unfold n
    rw [Nat.cast_add]
    change _ ≤ g * (N+1) + a
    linarith

private lemma slow_scale (hT : 1 ≤ T) (hC : 0 < C) {n N : ℕ}
    (hc : C * (2 * (N : ℝ))^2 ≤ Real.exp (g*N))
    (hn : (n : ℝ) ≤ 2 * N * height T)
    (hl : g*N + (Real.log T + 2 * Real.log (height T)) ≤ g*n) :
    C * (n : ℝ)^2 * Real.exp (-g*n) * T ≤ 1 := by
  have he : Real.exp (g*N) * (T * height T^2) ≤ Real.exp (g*n) := by
    have hu := Real.exp_le_exp.mpr hl
    rw [Real.exp_add, Real.exp_add, Real.exp_log (zero_lt_one.trans_le hT),
      two_mul, Real.exp_add, Real.exp_log (height_pos hT), ← sq] at hu
    exact hu
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_mul_eq_mul_div,
    div_le_iff₀ (Real.exp_pos _), one_mul]
  calc
    _ ≤ C * (2 * N * height T)^2 * T := by
      gcongr
    _ = C * (2 * (N : ℝ))^2 * (T * height T^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hc
      (mul_nonneg (zero_le_one.trans hT) (sq_nonneg _))).trans he

lemma log_product {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Real.log (2 * (a * b)) ≤ (1 + Real.log a / Real.log 2) * Real.log (2 * b) := by
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : Real.log 2 ≤ Real.log (2*b) := Real.log_le_log (by norm_num) (by linarith)
  rw [show 2 * (a * b) = a * (2 * b) by ring, Real.log_mul
    (zero_lt_one.trans_le ha).ne' (by positivity : 2*b ≠ 0)]
  have he := mul_le_mul_of_nonneg_left hd (div_nonneg (Real.log_nonneg ha) hc.le)
  rw [div_mul_cancel₀ _ hc.ne'] at he
  linarith

private lemma size_scale (hT : 1 ≤ T) (hη : 0 ≤ η) {n N : ℕ}
    (hN : 1 ≤ (N : ℝ)) (hnN : N ≤ n)
    (hn : (n : ℝ) ≤ 2 * N * height T)
    (hu : g*n ≤ g*(N+1) + (Real.log T + 2 * Real.log (height T))) :
    (n : ℝ) * Real.log (2*n) * Real.exp ((η*g)*n) ≤
      (2 * N * (1 + Real.log (2*N) / Real.log 2) * Real.exp (η * (g*(N+1)))) * loss η T := by
  have hn1 : 1 ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hnN)
  have hp := height_pos hT
  have hlog : Real.log (2*n) ≤
      (1 + Real.log (2*N) / Real.log 2) * Real.log (2 * height T) := by
    refine (Real.log_le_log (by positivity : 0 < 2*(n : ℝ))
      (mul_le_mul_of_nonneg_left hn (by norm_num))).trans ?_
    exact log_product (by linarith : 1 ≤ 2 * (N : ℝ)) (height_one hT)
  have hlog0 : 0 ≤ Real.log (2*n) := Real.log_nonneg (by linarith)
  have he : Real.exp ((η*g)*n) ≤
      Real.exp (η * (g*(N+1))) * (T^η * height T^(2*η)) := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hT), Real.rpow_def_of_pos hp,
      ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hu hη]
  refine (mul_le_mul (mul_le_mul hn hlog hlog0 (by positivity))
    he (Real.exp_pos _).le (mul_nonneg (by positivity) (hlog0.trans hlog))).trans ?_
  unfold loss
  rw [Real.rpow_add hp, Real.rpow_one]
  exact le_of_eq (by ring)

/-- There is one multiplicative constant for all observation times.
The choice of scale works for every trial family with these exponents. -/
theorem select (hg : 0 < g) (hη : 0 ≤ η) (hC : 0 < C) (N₀ : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 1 ≤ T → ∃ n : ℕ, N₀ ≤ n ∧
      C * (n : ℝ)^2 * Real.exp (-g*n) * T ≤ 1 ∧
      (n : ℝ) * Real.log (2*n) * Real.exp ((η*g)*n) ≤ K * loss η T := by
  obtain ⟨N,hN₀,hN,hc⟩ := offset hg hC N₀
  have hN1 : 1 ≤ (N : ℝ) := (le_add_of_nonneg_right (by positivity : 0 ≤ 3/g)).trans hN
  refine ⟨2 * N * (1 + Real.log (2*N) / Real.log 2) * Real.exp (η * (g*(N+1))), ?_, ?_⟩
  · have hl := Real.log_nonneg (by linarith : 1 ≤ 2 * (N : ℝ))
    have hd := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  intro T hT
  obtain ⟨n,hnN,hn,hl,hu⟩ := ceil_scale hg hT hN
  exact ⟨n,hN₀.trans hnN,slow_scale hT hC hc hn hl,size_scale hT hη hN1 hnN hn hu⟩

end Slow

end Mbl.Limits
