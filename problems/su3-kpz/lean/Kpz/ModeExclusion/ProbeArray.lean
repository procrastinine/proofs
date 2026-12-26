import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Products with many factors close to one

For the squared modulus `k` of a characteristic function in some direction and its value `k₂` in the
doubled direction, `1 - k₂ = 4(1 - k) - 2a` with a nonnegative quartic term `a`. A Gaussian has
`k₂ = k⁴`. Suppose that a product of such factors satisfies `k₂ = k⁴` approximately in two directions.
Every factor satisfies it approximately, and the factors far from one are few. Then the quartic
terms of all others add up to a small number in both directions, hence in their sum. The estimate
`array_bound` expresses this for finitely many factors.
-/

noncomputable section

open Finset

namespace Kpz.ModeExclusion

/-- The deviation from the Gaussian identity `k₂ = k⁴` on a logarithmic scale. -/
def deviation (k k₂ : ℝ) : ℝ := Real.log k₂ - 4 * Real.log k

lemma abs_log_one_sub_add {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : |Real.log (1 - x) + x| ≤ 2 * x ^ 2 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [abs_of_nonneg h0]; linarith) 1
  simp only [sum_range_one, Nat.cast_zero, zero_add, pow_one, div_one, abs_of_nonneg h0] at h
  rw [add_comm]
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  norm_num
  nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.2 h1)]

/-- For a factor close to one, the deviation is the quartic term up to a quadratic error. -/
lemma deviation_small {k k₂ a : ℝ} (hk : k ≤ 1) (hk₂ : k₂ ≤ 1) (ha : 0 ≤ a)
    (h : 1 - k₂ = 4 * (1 - k) - 2 * a) (hs : 1 - k ≤ 1 / 8) :
    |deviation k k₂ - 2 * a| ≤ 40 * (1 - k) ^ 2 := by
  have h1 := abs_log_one_sub_add (x := 1 - k) (by linarith) (by linarith)
  have h2 := abs_log_one_sub_add (x := 1 - k₂) (by linarith) (by linarith)
  rw [sub_sub_cancel] at h1 h2
  have h3 : (1 - k₂) ^ 2 ≤ 16 * (1 - k) ^ 2 := by nlinarith
  have e : deviation k k₂ - 2 * a =
      (Real.log k₂ + (1 - k₂)) - 4 * (Real.log k + (1 - k)) := by
    rw [deviation]; linear_combination -h
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith

/-- One factor observed in two directions and in their sum. -/
structure Factor where
  k : Fin 3 → ℝ
  k₂ : Fin 3 → ℝ
  a : Fin 3 → ℝ
  pos : ∀ u, 0 < k u
  le_one : ∀ u, k u ≤ 1
  le_one₂ : ∀ u, k₂ u ≤ 1
  nonneg : ∀ u, 0 ≤ a u
  double : ∀ u, 1 - k₂ u = 4 * (1 - k u) - 2 * a u
  split : 1 - k 2 ≤ 2 * ((1 - k 0) + (1 - k 1))
  split₄ : a 2 ≤ 8 * (a 0 + a 1)

namespace Factor

variable (f : Factor)

/-- The distance from one in the first two directions. -/
def cost : ℝ := (1 - f.k 0) + (1 - f.k 1)

lemma cost_nonneg : 0 ≤ f.cost := by
  have := f.le_one 0; have := f.le_one 1; unfold cost; linarith

lemma loss_le (u : Fin 3) : 1 - f.k u ≤ 2 * f.cost := by
  have h0 := f.le_one 0; have h1 := f.le_one 1
  have := f.split
  fin_cases u <;> simp only [cost, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

lemma cost_le_log : f.cost ≤ -Real.log (f.k 0) - Real.log (f.k 1) := by
  have h0 := Real.log_le_sub_one_of_pos (f.pos 0)
  have h1 := Real.log_le_sub_one_of_pos (f.pos 1)
  unfold cost; linarith

lemma small {δ : ℝ} (hδ : δ ≤ 1 / 16) (h : f.cost < δ) (u : Fin 3) :
    |deviation (f.k u) (f.k₂ u) - 2 * f.a u| ≤ 160 * δ * f.cost := by
  have h1 := f.loss_le u
  have h2 := deviation_small (f.le_one u) (f.le_one₂ u) (f.nonneg u) (f.double u) (by linarith)
  refine h2.trans ?_
  have h3 := f.cost_nonneg
  have h4 := f.le_one u
  have h5 : (1 - f.k u) ^ 2 ≤ (2 * f.cost) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
  nlinarith

end Factor

/-- **A product of factors which are individually almost Gaussian is almost Gaussian in the sum of two
directions if it is so in each of them.** -/
theorem array_bound {κ : Type*} (s : Finset κ) (f : κ → Factor) {C δ η θ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 16) (hη : 0 ≤ η) (hC : ∑ j ∈ s, (f j).cost ≤ C)
    (hdev : ∀ j ∈ s, ∀ u, |deviation ((f j).k u) ((f j).k₂ u)| ≤ η)
    (h0 : |∑ j ∈ s, deviation ((f j).k 0) ((f j).k₂ 0)| ≤ θ)
    (h1 : |∑ j ∈ s, deviation ((f j).k 1) ((f j).k₂ 1)| ≤ θ) :
    |∑ j ∈ s, deviation ((f j).k 2) ((f j).k₂ 2)| ≤ 17 * (θ + C / δ * η + 160 * δ * C) := by
  classical
  obtain ⟨b, hb⟩ : ∃ b, b = s.filter fun j => δ ≤ (f j).cost := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = s.filter fun j => ¬ δ ≤ (f j).cost := ⟨_, rfl⟩
  have hsum : ∀ g : κ → ℝ, ∑ j ∈ s, g j = ∑ j ∈ b, g j + ∑ j ∈ r, g j := fun g => by
    rw [hb, hr, sum_filter_add_sum_filter_not]
  have hcn : ∀ j ∈ s, 0 ≤ (f j).cost := fun j _ => (f j).cost_nonneg
  have hbs : b ⊆ s := by rw [hb]; exact filter_subset _ _
  have hrs : r ⊆ s := by rw [hr]; exact filter_subset _ _
  -- the factors far from one are few
  have hcard : (b.card : ℝ) ≤ C / δ := by
    rw [le_div_iff₀ hδ0]
    calc (b.card : ℝ) * δ = ∑ _j ∈ b, δ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ b, (f j).cost := sum_le_sum fun j hj => by
          rw [hb, mem_filter] at hj; exact hj.2
      _ ≤ ∑ j ∈ s, (f j).cost := sum_le_sum_of_subset_of_nonneg hbs fun j hj _ => hcn j hj
      _ ≤ C := hC
  have hbig : ∀ u, |∑ j ∈ b, deviation ((f j).k u) ((f j).k₂ u)| ≤ C / δ * η := fun u =>
    calc |∑ j ∈ b, deviation ((f j).k u) ((f j).k₂ u)|
        ≤ ∑ j ∈ b, |deviation ((f j).k u) ((f j).k₂ u)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ b, η := sum_le_sum fun j hj => hdev j (hbs hj) u
      _ = b.card * η := by rw [sum_const, nsmul_eq_mul]
      _ ≤ C / δ * η := mul_le_mul_of_nonneg_right hcard hη
  have hsmall : ∀ u, |∑ j ∈ r, deviation ((f j).k u) ((f j).k₂ u) - 2 * ∑ j ∈ r, (f j).a u| ≤
      160 * δ * C := fun u =>
    calc |∑ j ∈ r, deviation ((f j).k u) ((f j).k₂ u) - 2 * ∑ j ∈ r, (f j).a u|
        = |∑ j ∈ r, (deviation ((f j).k u) ((f j).k₂ u) - 2 * (f j).a u)| := by
          rw [sum_sub_distrib, mul_sum]
      _ ≤ ∑ j ∈ r, |deviation ((f j).k u) ((f j).k₂ u) - 2 * (f j).a u| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ r, 160 * δ * (f j).cost := sum_le_sum fun j hj => by
          rw [hr, mem_filter] at hj; exact (f j).small hδ (not_le.1 hj.2) u
      _ = 160 * δ * ∑ j ∈ r, (f j).cost := by rw [mul_sum]
      _ ≤ 160 * δ * C := mul_le_mul_of_nonneg_left
          ((sum_le_sum_of_subset_of_nonneg hrs fun j hj _ => hcn j hj).trans hC) (by positivity)
  have ha : ∑ j ∈ r, (f j).a 2 ≤ 8 * (∑ j ∈ r, (f j).a 0 + ∑ j ∈ r, (f j).a 1) := by
    rw [← sum_add_distrib, mul_sum]
    exact sum_le_sum fun j _ => (f j).split₄
  have ha0 : 0 ≤ ∑ j ∈ r, (f j).a 2 := sum_nonneg fun j _ => (f j).nonneg 2
  rw [hsum] at h0 h1 ⊢
  have b0 := abs_le.1 (hbig 0); have b1 := abs_le.1 (hbig 1); have b2 := abs_le.1 (hbig 2)
  have s0 := abs_le.1 (hsmall 0); have s1 := abs_le.1 (hsmall 1); have s2 := abs_le.1 (hsmall 2)
  have h0 := abs_le.1 h0; have h1 := abs_le.1 h1
  rw [abs_le]
  constructor <;> linarith [b0.1, b0.2, b1.1, b1.2, b2.1, b2.2, s0.1, s0.2, s1.1, s1.2, s2.1, s2.2,
    h0.1, h0.2, h1.1, h1.2]

/-- The product in the third direction stays away from zero. -/
theorem array_lower {κ : Type*} (s : Finset κ) (f : κ → Factor) {C ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1)
    (hC : ∑ j ∈ s, (f j).cost ≤ C) (hk : ∀ j ∈ s, ε ≤ (f j).k 2) :
    -∑ j ∈ s, Real.log ((f j).k 2) ≤ (4 + 16 * -Real.log ε) * C := by
  have hl : 0 ≤ -Real.log ε := by linarith [Real.log_nonpos hε0.le hε]
  have h : ∀ j ∈ s, -Real.log ((f j).k 2) ≤ (4 + 16 * -Real.log ε) * (f j).cost := by
    intro j hj
    have h1 := (f j).cost_nonneg
    have h2 := (f j).loss_le 2
    have h3 := (f j).le_one 2
    by_cases hs : (f j).cost < 1 / 16
    · have h4 := (abs_le.1 (abs_log_one_sub_add (x := 1 - (f j).k 2) (by linarith) (by linarith))).1
      rw [sub_sub_cancel] at h4
      have h5 : 0 ≤ -Real.log ε * (f j).cost := mul_nonneg hl h1
      nlinarith
    · have h4 := Real.log_le_log hε0 (hk j hj)
      have h5 : -Real.log ε * 1 ≤ -Real.log ε * (16 * (f j).cost) :=
        mul_le_mul_of_nonneg_left (by linarith [not_lt.1 hs]) hl
      linarith
  rw [← sum_neg_distrib]
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hC (by linarith)

end Kpz.ModeExclusion
