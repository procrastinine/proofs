module

public import Squeezing.WeakAxisChain
public import Squeezing.GraphSpinQuenchWords

@[expose] public section

/-!
# A discrete trace inequality

A pair amplitude at the first separation can be compared to any
average of the next b values through the sum of squared increments.
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} [NeZero N] {b : ℕ} {g a h : ℝ} {v w : Space N}

namespace Trace
open GraphSpin.Quench (single double double_iff single_z)
open HybridProduct


theorem partial_sq (f : ℕ → ℂ) (k : ℕ) :
    ‖∑ l ∈ range k, f l‖^2 ≤ (k:ℝ)*∑ l ∈ range k, ‖f l‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq (range k) (fun _ => (1:ℝ)) (fun l => ‖f l‖)

theorem first_at (f d : ℕ → ℂ) (hd : ∀ l, l+1 < b → d l = f l-f (l+1))
    {k : ℕ} (hk : k < b) :
    ‖f 0‖^2 ≤ 2*‖f k‖^2 + 2*(b:ℝ)*∑ l ∈ range b, ‖d l‖^2 := by
  have he : (∑ l ∈ range k, d l) = f 0 - f k := by
    refine Eq.trans (sum_congr rfl (g := fun l => f l - f (l+1))
      (fun l hl => hd l (lt_of_le_of_lt (mem_range.mp hl) hk))) ?_
    exact sum_range_sub' f k
  have hh : ‖f 0-f k‖^2 ≤ (b:ℝ)*∑ l ∈ range b, ‖d l‖^2 := by
    rw [←he]
    refine (partial_sq d k).trans (mul_le_mul (by exact_mod_cast hk.le) ?_
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    exact sum_le_sum_of_subset_of_nonneg (range_mono hk.le) (fun _ _ _ => sq_nonneg _)
  have hs : ‖f 0‖^2 ≤ (‖f 0-f k‖+‖f k‖)^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    simpa only [sub_add_cancel] using norm_add_le (f 0-f k) (f k)
  linarith only [hs,hh,sq_nonneg (‖f 0-f k‖-‖f k‖)]

theorem first (f d : ℕ → ℂ) (hd : ∀ l, l+1 < b → d l = f l-f (l+1)) :
    (b:ℝ)*‖f 0‖^2 ≤
      2*(∑ l ∈ range b, ‖f l‖^2) + 2*(b:ℝ)^2*∑ l ∈ range b, ‖d l‖^2 := by
  have hh := sum_le_sum (s := range b) fun k hk => first_at f d hd (mem_range.mp hk)
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,←mul_sum,sum_const,card_range,
    nsmul_eq_mul] at hh
  linarith only [hh]

end Trace
end Squeezing.WeakAxis
