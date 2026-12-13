module

public import Mbl.Heisenberg.Preparation.Size

/-!
# Fitting the preliminary intervals at strong disorder
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Rotation

open Real (log exp)
open Filter

namespace Start

/-- Use a middle interval much longer than the exponent in the
spectral test, so that the rotation estimates can absorb any fixed
multiple of the regularity cost. -/
def middle (r : ℕ) := (corePower r)^2

def length (r : ℕ) := 10*r * (3*middle r+2)

def regularity (r : ℕ) (u : ℝ) := ((1000*corePower r:ℕ):ℝ) * log u

def precision (r : ℕ) (u : ℝ) := (middle r:ℝ)*log u

def coefficient : ℝ := 1/(4096*32)

variable {r : ℕ} {C W T u : ℝ}

lemma middle_le (r : ℕ) : corePower r ≤ middle r :=
  le_self_pow₀ (CoreProblem.degree_pos r) (by decide)

lemma length_lower (hr : 1 ≤ r) : 3*middle r+2 ≤ length r :=
  Nat.le_mul_of_pos_left _ (by omega : 0 < 10*r)

lemma power_le (hr : 1 ≤ r) : corePower r ≤ length r := by
  have := middle_le r
  have := length_lower hr
  omega

lemma length_pos (hr : 1 ≤ r) : 1 ≤ length r :=
  (CoreProblem.degree_pos _).trans (power_le hr)

lemma length_upper (r : ℕ) : 24576 * length r ≤ 2^(25*r+121) := by
  have hm : middle r = 2^(24*r+100) := by
    rw [middle,corePower,← pow_mul]
    congr 1
    omega
  have hn : 1 ≤ middle r := (CoreProblem.degree_pos _).trans (middle_le r)
  have hb := Nat.mul_le_mul (Nat.mul_le_mul_left 10 (show r ≤ 2^r from Nat.lt_two_pow_self.le))
    (by omega : 3*middle r+2 ≤ 5*middle r)
  refine (Nat.mul_le_mul_left 24576 hb).trans ?_
  rw [hm,show 25*r+121 = 21+(r+(24*r+100)) by omega,pow_add (2:ℕ) 21,pow_add (2:ℕ) r]
  ring_nf
  omega

lemma fit (hW : 1 < W) (hL : 1000 ≤ log (log W))
    (hr : (r:ℝ) ≤ log (log W) / 32 + 1) : 24576 * (length r:ℝ) ≤ log W := by
  have ha := Real.log_pos hW
  have hl : (24576:ℝ)*length r ≤ 2^(25*r+121) := by exact_mod_cast length_upper r
  refine hl.trans ((Real.log_le_log_iff (by positivity) (by linarith)).mp ?_)
  rw [Real.log_pow]
  push_cast
  exact (mul_le_of_le_one_right (by positivity)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))] : log 2 ≤ 1)).trans
      (by linarith)

structure Admissible (C W T u : ℝ) (r : ℕ) : Prop where
  model : W = u^4096
  rank : 1 ≤ r
  large : 2^20 ≤ u
  power : (corePower r : ℝ) ≤ u
  size : (2:ℝ)^(6*length r) ≤ u
  cells : (length r:ℝ) ≤ T
  trials : T ≤ (r:ℝ)*log u
  regular : T ≤ regularity r u
  precision_le : C*regularity r u ≤ precision r u

lemma available (hW : 1 < W) (hL : 1000 ≤ log (log W))
    (hc : C * 1000 ≤ (corePower ⌈log (log W)/32⌉₊:ℝ)) :
    ∃ u r, Admissible C W (coefficient * log W * log (log W)) u r := by
  let r := ⌈log (log W)/32⌉₊
  let u := exp (log W/4096)
  have hl := Real.log_pos hW
  have ht : 0 < log (log W) / 32 := by linarith
  have hr : 1 ≤ r := Nat.ceil_pos.mpr ht
  have hr' : log (log W) / 32 ≤ (r:ℝ) := Nat.le_ceil _
  have hu : log u = log W/4096 := Real.log_exp _
  have hlog : 0 ≤ log u := by rw [hu]; linarith
  have hb := fit (r := r) hW hL (Nat.ceil_lt_add_one ht.le).le
  have hsize : (2:ℝ)^(6*length r) ≤ u := by
    refine (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp ?_
    rw [Real.log_pow,hu]
    push_cast
    have h₂ : log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
    exact (mul_le_of_le_one_right (by positivity) h₂).trans (by linarith)
  have hp : 20 ≤ 6*length r := by
    have := power_le hr
    have := CoreProblem.degree_large r
    omega
  have hlarge : (2:ℝ)^20 ≤ u := (pow_le_pow_right₀ (by norm_num) hp).trans hsize
  have hd : (corePower r:ℝ) ≤ u := by
    refine le_trans ?_ hsize
    exact_mod_cast (show corePower r ≤ 6*length r by have := power_le hr; omega).trans
      Nat.lt_two_pow_self.le
  have htrial : coefficient * log W * log (log W) ≤ (r:ℝ)*log u := by
    rw [coefficient,hu]
    linarith [mul_le_mul_of_nonneg_left hr' hl.le]
  refine ⟨u,r,⟨?_,hr,hlarge,hd,hsize,?_,htrial,?_,?_⟩⟩
  · unfold u
    rw [← Real.exp_nat_mul,show ((4096:ℕ):ℝ) * (log W / 4096) = log W by norm_num; ring,
      Real.exp_log (zero_lt_one.trans hW)]
  · unfold coefficient
    linarith [mul_le_mul_of_nonneg_left hL hl.le]
  · refine htrial.trans (mul_le_mul_of_nonneg_right ?_ hlog)
    exact_mod_cast (CoreProblem.rank_le r).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 1000))
  · rw [regularity,precision,← mul_assoc,middle,Nat.cast_pow,sq,Nat.cast_mul,Nat.cast_ofNat,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)) hlog

/-- At the ratio used for the rotation theorem one can give a
sufficient threshold for W without a limiting argument. -/
theorem available_explicit (hW : 1 < W) (hL : 1000 ≤ log (log W)) :
    ∃ u r, Admissible (10^24) W (coefficient * log W * log (log W)) u r := by
  apply available hW hL
  have hr : (4:ℝ) ≤ ⌈log (log W) / 32⌉₊ :=
    le_trans (by linarith) (Nat.le_ceil _)
  have hk : 4 ≤ ⌈log (log W)/32⌉₊ := by exact_mod_cast hr
  have hd : 2^98 ≤ corePower ⌈log (log W)/32⌉₊ :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  exact (by norm_num : (10:ℝ)^24 * 1000 ≤ ↑((2:ℕ)^98)).trans (Nat.cast_le.mpr hd)

theorem eventually_available (C : ℝ) : ∀ᶠ W : ℝ in atTop,
    ∃ u r, Admissible C W (coefficient * log W * log (log W)) u r := by
  have hl := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (1:ℝ),hl.eventually (eventually_ge_atTop 1000),
    hl.eventually (eventually_ge_atTop (32000*C))] with W hW hL hc
  apply available hW hL
  have hh : C*1000 ≤ log (log W) / 32 := by
    rw [Function.comp_apply] at hc
    linarith
  exact (hh.trans (Nat.le_ceil _)).trans (Nat.cast_le.mpr (CoreProblem.rank_le _))

end Start

end Rotation

end Mbl.Heisenberg
