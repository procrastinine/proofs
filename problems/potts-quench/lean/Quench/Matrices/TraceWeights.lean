module

public import Quench.Matrices.TraceRecursion

/-!
# From an individual gap to the recurrence for a family of positive traces
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.TraceBound

open Real

variable {F : ℕ → ℕ → ℝ} {g d B : ℝ} {N n m k : ℕ}

variable {ι : Type*} [Fintype ι] {u : ι → ℝ}

theorem power_upper {x : ℝ} (hx : 0 ≤ x) (h : x ≤ exp (g/n)) (m : ℕ) :
    x^m ≤ exp (g*m/n) := by
  refine le_trans (pow_le_pow_left₀ hx h m) ?_
  rw [← exp_nat_mul]
  exact le_of_eq (by ring_nf)

theorem power_rel {x : ℝ} (hg : 0 ≤ g) (hx : 0 ≤ x) (h : x ≤ exp (g/n)) (hm : k ≤ m) :
    x^m ≤ exp (g*m/n) * x^k := by
  have he := power_upper hx h (m-k)
  have hh : g*((m-k:ℕ):ℝ)/n ≤ g*m/n := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le m k) hg) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (he.trans (exp_le_exp.mpr hh)) (by positivity))
  rw [← pow_add,Nat.sub_add_cancel hm]

theorem power_drop {x : ℝ} (hd : 0 < d) (hn : 0 < n) (hx : 0 ≤ x)
    (h : x ≤ exp (-d/n)) (hm : k+n ≤ m) : x^m ≤ exp (-d) * x^k := by
  have he := power_upper hx h (m-k)
  have hh : -d*((m-k:ℕ):ℝ)/n ≤ -d := by
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonpos_left (by exact_mod_cast (by omega : n ≤ m-k)) (neg_nonpos.mpr hd.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (he.trans (exp_le_exp.mpr hh)) (by positivity))
  rw [← pow_add,Nat.sub_add_cancel (by omega : k ≤ m)]

theorem sum_drop {E : ι → ℝ} (hd : 0 < d) (hn : 0 < n)
    (h₀ : (∑ i, if 0 < E i then 0 else (1:ℝ)) = 1)
    (hu : ∀ i, 0 ≤ u i) (h : ∀ i, u i ≤ exp (g/n))
    (he : ∀ i, 0 < E i → u i ≤ exp (-d/n)) (hm : k+n ≤ m) :
    (∑ i, u i^m) ≤ exp (g*m/n) + exp (-d) * ∑ i, u i^k := by
  have hh (i) : u i^m ≤
      exp (g*m/n) * (if 0 < E i then 0 else 1) + exp (-d)*u i^k := by
    have hp := hu i
    split
    · rename_i hi
      rw [mul_zero,zero_add]
      exact power_drop hd hn hp (he i hi) hm
    rw [mul_one]
    exact (power_upper hp (h i) m).trans (le_add_of_nonneg_right (by positivity))
  have ht := sum_le_sum (s := univ) (fun i _ => hh i)
  rwa [sum_add_distrib,← mul_sum,← mul_sum,h₀,mul_one] at ht

end Quench.TraceBound
end
