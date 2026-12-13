module

public import Monitored.PauliWalk
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Finite bounds for the propagation of the two moments
-/

@[expose] public section
noncomputable section

open Finset Filter Topology

namespace Monitored.Pauli


variable {d γ a m r : ℝ}

theorem rotation_bounds (hd : 4 ≤ d) (hg : 0 ≤ γ) (hg' : γ ≤ 1/4)
    (hm : 0 ≤ m) (hma : m ≤ a) :
    0 ≤ rotate d γ a m ∧ rotate d γ a m ≤ a ∧ (1-2*γ)*m ≤ rotate d γ a m ∧
    rotate d γ a m ≤ (1-γ)*m + 6*γ*a/d ∧ rotate d γ a m ≤ m + 6*γ*a/d := by
  have hp : 0 < d := by linarith
  have ha : 0 ≤ a := hm.trans hma
  have h : 0 < d^2-1 := by nlinarith
  have hc : 0 ≤ d^2-1-γ*d*(d+3) := by
    nlinarith [mul_le_mul_of_nonneg_right hg' (show 0 ≤ d*(d+3) by positivity)]
  have hs : rotate d γ a m ≤ (1-γ)*m + 6*γ*a/d := by
    unfold rotate
    field_simp
    linarith [show 0 ≤ (3*d+1)*γ*d*m by positivity,
      mul_nonneg (show 0 ≤ 2*d^2-6 by nlinarith) (mul_nonneg hg ha)]
  refine ⟨div_nonneg (add_nonneg (mul_nonneg hc hm) (by positivity)) h.le, ?_, ?_, hs, ?_⟩
  · rw [rotate, div_le_iff₀ h]
    linarith [mul_le_mul_of_nonneg_left hma hc,
      mul_nonneg (show 0 ≤ d-1 by linarith) (show 0 ≤ γ*d*a by positivity)]
  · rw [rotate, le_div_iff₀ h]
    linarith [mul_nonneg (show 0 ≤ d^2-3*d-2 by nlinarith) (mul_nonneg hg hm),
      show 0 ≤ γ*d*a by positivity]
  · linarith [mul_nonneg hg hm]

theorem readout_bounds (hd : 4 ≤ d) (hr : 0 ≤ r) (hra : r ≤ a) :
    a ≤ normNext d a r ∧ normNext d a r ≤ (1+7/d)*a ∧
    statNext d a r ≤ normNext d a r ∧
    r+4*a/d ≤ statNext d a r ∧ statNext d a r ≤ r+10*a/d := by
  have hp : 0 < d := by linarith
  have ha : 0 ≤ a := hr.trans hra
  have h : 0 < d^2-1 := by nlinarith
  unfold normNext statNext
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ h]
    linarith [mul_nonneg (show 0 ≤ 6*d-7 by linarith) ha, mul_nonneg hp.le hr]
  · field_simp
    linarith [mul_le_mul_of_nonneg_left hra (sq_nonneg d),
      mul_nonneg (show 0 ≤ d-1 by linarith) ha]
  · rw [div_le_div_iff_of_pos_right h]
    linarith [mul_le_mul_of_nonneg_left hra (show 0 ≤ d^2+2*d-8 by nlinarith)]
  · field_simp
    linarith [mul_nonneg (show 0 ≤ 3*d-7 by linarith) (mul_nonneg hp.le hr)]
  · field_simp
    linarith [mul_le_mul_of_nonneg_left hra (sq_nonneg d), mul_nonneg hp.le hr,
      mul_nonneg (show 0 ≤ 3*d^2-10 by nlinarith) ha]

structure Evolution (d γ : ℝ) (a m : ℕ → ℝ) : Prop where
  large : 4 ≤ d
  pos : 0 ≤ γ
  small : γ ≤ 1/4
  start : a 0 = 1
  initial : 0 ≤ m 0 ∧ m 0 ≤ a 0
  norm (i : ℕ) : a (i+1) = normNext d (a i) (rotate d γ (a i) (m i))
  stat (i : ℕ) : m (i+1) = statNext d (a i) (rotate d γ (a i) (m i))

namespace Evolution

variable {a m : ℕ → ℝ} (H : Evolution d γ a m)
include H

theorem d_pos : 0 < d := by linarith [H.large]

theorem bounds (i : ℕ) : 1 ≤ a i ∧ 0 ≤ m i ∧ m i ≤ a i := by
  induction i with
  | zero => exact ⟨H.start.ge, H.initial⟩
  | succ i ih =>
    obtain ⟨ha, hm, hm'⟩ := ih
    obtain ⟨hr, hr', -⟩ := rotation_bounds H.large H.pos H.small hm hm'
    obtain ⟨hl, _, hmn, hml, _⟩ := readout_bounds H.large hr hr'
    rw [H.norm, H.stat]
    have hp := H.d_pos
    have hterm : 0 ≤ 4 * a i / d := div_nonneg (by linarith) hp.le
    exact ⟨ha.trans hl, (add_nonneg hr hterm).trans hml, hmn⟩

theorem rot (j : ℕ) : 0 ≤ rotate d γ (a j) (m j) ∧ rotate d γ (a j) (m j) ≤ a j ∧
    (1-2*γ)*m j ≤ rotate d γ (a j) (m j) ∧
    rotate d γ (a j) (m j) ≤ (1-γ)*m j + 6*γ*a j/d ∧
    rotate d γ (a j) (m j) ≤ m j + 6*γ*a j/d :=
  rotation_bounds H.large H.pos H.small (H.bounds j).2.1 (H.bounds j).2.2

theorem steps (j : ℕ) : a (j+1) ≤ (1+7/d)*a j ∧
    rotate d γ (a j) (m j) + 4*a j/d ≤ m (j+1) ∧
    m (j+1) ≤ rotate d γ (a j) (m j) + 10*a j/d := by
  obtain ⟨_, ha, _, hm, hm'⟩ := readout_bounds H.large (H.rot j).1 (H.rot j).2.1
  rw [H.norm, H.stat]
  exact ⟨ha, hm, hm'⟩

theorem growth (j : ℕ) : a j ≤ Real.exp (7*(j:ℝ)/d) := by
  induction j with
  | zero => simp [H.start]
  | succ j ih =>
    have h := H.d_pos
    have hl : 1+7/d ≤ Real.exp (7/d) := by linarith [Real.add_one_le_exp (7/d)]
    refine (H.steps j).1.trans ((mul_le_mul hl ih (by linarith [(H.bounds j).1])
      (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add]
    push_cast
    exact le_of_eq (congrArg _ (by ring))

theorem norm_sum (n : ℕ) : ∑ j ∈ range n, a j ≤ (n:ℝ) * Real.exp (7*n/d) := by
  calc
    _ ≤ ∑ _j ∈ range n, Real.exp (7*n/d) := by
      refine sum_le_sum fun j hj => (H.growth j).trans ?_
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast (mem_range.mp hj).le) (by norm_num))
        H.d_pos.le)
    _ = _ := by simp

theorem pay (j : ℕ) :
    γ * rotate d γ (a j) (m j) ≤ m j - m (j+1) + 16*a j/d := by
  obtain ⟨_, _, _, hu, hv⟩ := H.rot j
  obtain ⟨_, _, hw⟩ := H.steps j
  have hp := H.d_pos
  have ha : 0 ≤ a j := by linarith [(H.bounds j).1]
  have he : 6 * γ * a j/d ≤ 2 * a j/d := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith [H.small]) ha) hp.le
  have hh := mul_le_mul_of_nonneg_left (hv.trans (add_le_add_right he _)) H.pos
  have hg := mul_le_mul_of_nonneg_right H.small (show 0 ≤ 2*a j/d by positivity)
  have : 0 ≤ a j / d := by positivity
  simp only [div_eq_mul_inv] at *
  linarith

theorem upper (n : ℕ) : γ * ∑ j ∈ range n, rotate d γ (a j) (m j) ≤
    1 + 16 * ((n:ℝ)*Real.exp (7*n/d))/d := by
  have h := sum_le_sum (s := range n) (fun j _ => H.pay j)
  rw [← Finset.mul_sum, sum_add_distrib, sum_range_sub', ← Finset.sum_div, ← Finset.mul_sum] at h
  have hl := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (H.norm_sum n)
    (show (0:ℝ) ≤ 16 by norm_num)) H.d_pos.le
  linarith [H.initial.2, H.start, (H.bounds n).2.1]

theorem cumulative (n : ℕ) :
    4*(n:ℝ)/d ≤ m n + 2*γ*∑ j ∈ range n, m j := by
  induction n with
  | zero => simpa using H.initial.1
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    have hl : 4/d ≤ 4*a n/d :=
      div_le_div_of_nonneg_right (by linarith [(H.bounds n).1]) H.d_pos.le
    have he := (H.steps n).2.1
    simp only [div_eq_mul_inv] at *
    linarith [(H.rot n).2.2.1]

theorem lower_m (n : ℕ) :
    2 * (n:ℝ) * (n-1) / d ≤ (1 + 2*γ*n) * ∑ j ∈ range n, m j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    have he := H.cumulative n
    simp only [div_eq_mul_inv] at *
    linarith [show 0 ≤ 2*γ*((n:ℝ)+1)*m n by
      have := H.pos
      have := (H.bounds n).2.1
      positivity]

theorem lower (n : ℕ) :
    (n:ℝ) * (n-1) / d ≤ (1 + 2*γ*n) * ∑ j ∈ range n, rotate d γ (a j) (m j) := by
  have hs : ∑ j ∈ range n, m j ≤ 2 * ∑ j ∈ range n, rotate d γ (a j) (m j) := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun j _ => ?_
    linarith [(H.rot j).2.2.1, mul_le_mul_of_nonneg_right H.small (H.bounds j).2.1]
  have hg := H.pos
  have he := H.lower_m n
  simp only [div_eq_mul_inv] at he ⊢
  linarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ 1 + 2*γ*n by positivity)]

end Evolution

end Monitored.Pauli
