module

public import Squeezing.GraphSpinSparseHighest

@[expose] public section

/-!
# Scaling the anisotropy estimate from one cutoff to every spin sector
-/

noncomputable section
namespace Squeezing.GraphSpin.Sparse
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange TowerIdentity
open scoped InnerProductSpace

variable {N l k R : ℕ} {B : Mat N} {b : ℝ} {I J : Finset (Fin N)}

open ProductEnergy (raising)
variable {v : Space N} {x : Config N} {i : Fin N}

variable {r : ℝ}

def average (B : Mat N) := (∑ i, B i i) / N

theorem average_sum (B : Mat N) : ∑ i, (B i i - average B) = 0 := by
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,average]
  by_cases hn : N = 0
  · subst N
    simp
  rw [mul_div_cancel₀ _ (by exact_mod_cast hn : (N:ℝ) ≠ 0),sub_self]

theorem mismatch_identity (B : Mat N) (b : ℝ) :
    mismatch B b ^ 2 = mismatch B (average B) ^ 2 + N * (average B - b)^2 := by
  have he (y : ℝ) : (y-b)^2 = (y-average B)^2 + (average B-b)^2 +
      (2*(average B-b))*(y-average B) := by ring
  rw [mismatch_sq,mismatch_sq]
  conv_lhs => arg 2; ext i; rw [he (B i i)]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,←Finset.mul_sum,average_sum,mul_zero,add_zero]

theorem mismatch_min (B : Mat N) (b : ℝ) : mismatch B (average B) ≤ mismatch B b := by
  apply le_of_sq_le_sq _ (show 0 ≤ mismatch B b from norm_nonneg _)
  rw [mismatch_identity B b]
  exact le_add_of_nonneg_right (by positivity)

theorem mismatch_constant (h : ∀ i, B i i = b) : mismatch B (average B) = 0 := by
  refine le_antisymm ((mismatch_min B b).trans ?_) (norm_nonneg _)
  apply le_of_sq_le_sq _ le_rfl
  simp [mismatch_sq,h]

/-- This scale uses a Euclidean field norm at the real cutoff r. The
mean diagonal gives the least error under subtraction of a scalar. -/
def gamma (B : Mat N) (r : ℝ) :=
  Real.sqrt r * (2 * profile B ⌊r⌋₊ + mismatch B (average B))

theorem gamma_nonneg (B : Mat N) (r : ℝ) : 0 ≤ gamma B r :=
  mul_nonneg (Real.sqrt_nonneg _) (add_nonneg
    (mul_nonneg (by norm_num) (profile_nonneg _ _)) (norm_nonneg _))

theorem profile_real (B : Mat N) (hr : 1 ≤ r) (l : ℕ) :
    profile B l ≤ (2 * (1 + (l:ℝ)/r)) * profile B ⌊r⌋₊ := by
  have hf := (Nat.one_le_floor_iff r).mpr hr
  refine (profile_scale B hf l).trans (mul_le_mul_of_nonneg_right ?_ (profile_nonneg B _))
  have hx : (1:ℝ) ≤ ⌊r⌋₊ := by exact_mod_cast hf
  have hy : r/2 ≤ ⌊r⌋₊ := by linarith only [Nat.lt_floor_add_one r,hx]
  have ha := div_le_div_of_nonneg_left (Nat.cast_nonneg l) (by linarith only [hr]) hy
  rw [div_div_eq_mul_div,mul_comm (l:ℝ) 2,mul_div_assoc] at ha
  linarith only [ha]

theorem gamma_scale (B : Mat N) (hr : 1 ≤ r) (l : ℕ) :
    Real.sqrt l * (2 * profile B l + mismatch B (average B)) ≤
      2 * gamma B r * (1+(l:ℝ)/r)^(3/2:ℝ) := by
  have hp := zero_lt_one.trans_le hr
  have hu : 1 ≤ 1+(l:ℝ)/r := le_add_of_nonneg_right (by positivity)
  have hh : Real.sqrt l ≤ Real.sqrt r * Real.sqrt (1+(l:ℝ)/r) := by
    rw [←Real.sqrt_mul hp.le]
    apply Real.sqrt_le_sqrt
    rw [mul_add,mul_one,mul_div_cancel₀ _ hp.ne']
    exact le_add_of_nonneg_left hp.le
  have he : 2 * profile B l + mismatch B (average B) ≤
      (2 * (1 + (l:ℝ)/r)) * (2 * profile B ⌊r⌋₊ + mismatch B (average B)) := by
    have ht := le_mul_of_one_le_left (show 0 ≤ mismatch B (average B) from norm_nonneg _)
      (show 1 ≤ 2 * (1 + (l:ℝ)/r) by linarith only [hu])
    linarith only [profile_real B hr l,ht]
  refine (mul_le_mul hh he
    (add_nonneg (mul_nonneg (by norm_num) (profile_nonneg _ _)) (norm_nonneg _))
    (by positivity)).trans_eq ?_
  rw [gamma,Real.sqrt_eq_rpow (1+(l:ℝ)/r),show (3/2:ℝ) = 1/2 + 1 by norm_num,
    Real.rpow_add (zero_lt_one.trans_le hu),Real.rpow_one]
  ring

theorem highest_gamma (B : Mat N) (hs : B.IsSymm) (hc : ∀ i, ∑ j, B i j = 0)
    (hr : 1 ≤ r) (l : ℕ) {v : Space N} (hq : jz N v = (spin N l:ℂ) • v)
    (hm : raising N v = 0) :
    ‖comm (raising N) (component Z B) v‖ ≤
      2 * gamma B r * (1+(l:ℝ)/r)^(3/2:ℝ) * ‖v‖ :=
  (highest B hs hc l (average B) hq hm).trans
    (mul_le_mul_of_nonneg_right (gamma_scale B hr l) (norm_nonneg _))

theorem highest_quadratic (B : Mat N) (hs : B.IsSymm) (hc : ∀ i, ∑ j, B i j = 0)
    (hr : 1 ≤ r) (l : ℕ) {v : Space N} (hq : jz N v = (spin N l:ℂ) • v)
    (hm : raising N v = 0) :
    ‖comm (raising N) (component Z B) v‖ ≤
      2 * gamma B r * (1+(l:ℝ)/r)^2 * ‖v‖ := by
  refine (highest_gamma B hs hc hr l hq hm).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) (gamma_nonneg _ _))) (norm_nonneg _))
  rw [←Real.rpow_natCast]
  have hp := zero_lt_one.trans_le hr
  exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (by positivity)) (by norm_num)

end Squeezing.GraphSpin.Sparse
