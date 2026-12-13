module

public import Quench.Matrices.TraceComparison
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# Uniform estimates from exchange of two lengths and damping of the excited states
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.TraceBound

open Real

variable {F : ℕ → ℕ → ℝ} {g d B : ℝ} {N n m k : ℕ}

/-- After removal of the bulk factor the estimate for the first
eigenvalue need only hold from above. -/
structure Bounds (F : ℕ → ℕ → ℝ) (B g d : ℝ) (N : ℕ) : Prop where
  base : 1 ≤ B
  growth : 0 ≤ g
  gap : 0 < d
  cutoff : 0 < N
  rotate : ∀ {n m : ℕ}, 0 < n → 0 < m → F n m = F m n
  nonneg : ∀ {n m : ℕ}, 0 < n → 0 ≤ F n m
  ceiling : ∀ {n m : ℕ}, 0 < n → F n m ≤ B^n * exp (g*m/n)
  powers : ∀ {n m k : ℕ}, 0 < n → k ≤ m → F n m ≤ exp (g*m/n) * F n k
  damp : ∀ {n m k : ℕ}, N ≤ n → Even n → k+n ≤ m →
    F n m ≤ exp (g*m/n) + exp (-d) * F n k

def shorter (n : ℕ) := 2 * (n/4)

theorem shorter_le (n : ℕ) : shorter n + shorter n ≤ n := by unfold shorter; omega

theorem shorter_base (hn : 4*N ≤ n) : N ≤ shorter n := by unfold shorter; omega

theorem shorter_ratio (hn : 4 ≤ n) : n ≤ 4 * shorter n := by unfold shorter; omega

theorem shorter_even (n : ℕ) : Even (shorter n) := even_two_mul _

def uniform (B g d : ℝ) (N : ℕ) := B^(4*N) * exp g + exp (4*g)/(1-exp (-d))

theorem uniform_pos (hb : 1 ≤ B) (hd : 0 < d) (g : ℝ) (N : ℕ) : 0 < uniform B g d N := by
  have hb' := zero_lt_one.trans_le hb
  have he := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hd))
  unfold uniform
  positivity

theorem uniform_step (hb : 1 ≤ B) (hd : 0 < d) (g : ℝ) (N : ℕ) :
    exp (4*g) + exp (-d)*uniform B g d N ≤ uniform B g d N := by
  have hb' := zero_lt_one.trans_le hb
  have he := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hd))
  have hh : exp (4*g) / (1-exp (-d)) ≤ uniform B g d N :=
    le_add_of_nonneg_left (by positivity)
  linarith [(div_le_iff₀ he).mp hh]

namespace Bounds

variable (H : Bounds F B g d N)
include H

theorem fixed (hn : 0 < n) (he : Even n) : F n (shorter n) ≤ uniform B g d N := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
  have hg := H.growth
  have hb := H.base
  have hb' := zero_lt_one.trans_le hb
  have hd := H.gap
  have hN := H.cutoff
  have hs := shorter_le n
  by_cases hx : 4*N ≤ n
  · have hm := shorter_base hx
    have hp := hN.trans_le hm
    rw [H.rotate hn hp]
    refine le_trans (H.damp hm (shorter_even n) (k := shorter (shorter n))
      (by have := shorter_le (shorter n);omega)) ?_
    refine le_trans (add_le_add ?_ (mul_le_mul_of_nonneg_left
      (ih _ (by omega) hp (shorter_even n)) (exp_pos _).le)) (uniform_step hb hd g N)
    rw [exp_le_exp,div_le_iff₀ (by positivity)]
    have hh : (n:ℝ) ≤ 4*shorter n := by exact_mod_cast shorter_ratio (by omega : 4 ≤ n)
    linarith [mul_le_mul_of_nonneg_left hh hg]
  refine (H.ceiling hn).trans ?_
  have ht := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hd))
  unfold uniform
  refine le_trans (mul_le_mul (pow_le_pow_right₀ hb (le_of_not_ge hx)) ?_
    (exp_pos _).le (by positivity)) (le_add_of_nonneg_right (by positivity))
  rw [exp_le_exp,div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : shorter n ≤ n)) hg

theorem longer (hn : 0 < n) (he : Even n) (hm : shorter n ≤ m) :
    F n m ≤ exp (g*m/n) * uniform B g d N :=
  (H.powers hn hm).trans (mul_le_mul_of_nonneg_left (H.fixed hn he) (exp_pos _).le)

theorem aspect (hn : 0 < n) (hm : 0 < m) (hen : Even n) (hem : Even m) :
    F n m ≤ exp (g*m/n + g*n/m) * uniform B g d N := by
  have hg := H.growth
  have hu := (uniform_pos H.base H.gap g N).le
  rcases le_total (shorter n) m with h|h
  · exact (H.longer hn hen h).trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))) hu)
  rw [H.rotate hn hm]
  have he : shorter m ≤ n := by have := shorter_le n;have := shorter_le m;omega
  exact (H.longer hm hem he).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (le_add_of_nonneg_left (by positivity))) hu)

end Bounds

end Quench.TraceBound
end
