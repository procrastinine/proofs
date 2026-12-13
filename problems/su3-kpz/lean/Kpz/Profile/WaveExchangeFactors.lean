import Kpz.Profile.WaveExchangeDimension
import Kpz.Profile.WaveExchangePolynomial
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Products over the cells of a rectangle
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Filter Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open scoped Matrix.Norms.L2Operator Topology Kronecker ComplexConjugate

namespace Kpz.Profile.Scatter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {d a s t : ℕ}


namespace Cells

/-- Product of translates of the positive integers over an `s` by `a` rectangle. -/
def block (s a b : ℕ) (x : ℝ) := ∏ r ∈ range s, ∏ i ∈ range a,
  (x+((r+b+1+i:ℕ):ℝ))

lemma positive (s a b : ℕ) {x : ℝ} (hx : |x| < 1) : 0 < block s a b x := by
  refine Finset.prod_pos fun r _ => Finset.prod_pos fun i _ => ?_
  push_cast
  linarith [(abs_lt.mp hx).1, Nat.cast_nonneg (α := ℝ) r,Nat.cast_nonneg (α := ℝ) b,
    Nat.cast_nonneg (α := ℝ) i]

lemma complex_block (s a b : ℕ) (x : ℝ) : (block s a b x:ℂ) =
    ∏ r ∈ range s, ∏ i ∈ range a, ((x:ℂ)+((r+b+1+i:ℕ):ℂ)) := by
  simp only [block,Complex.ofReal_prod,Complex.ofReal_add,Complex.ofReal_natCast]

lemma poly (s a b : ℕ) : PolyBound (s*a) (fun x : ℝ => (block s a b x:ℂ)) := by
  simp only [complex_block,← Fin.prod_univ_eq_prod_range]
  have h (r : Fin s) : PolyBound a (fun x : ℝ => ∏ i : Fin a,
      ((x:ℂ)+((r.val+b+1+i.val:ℕ):ℂ))) := by
    simpa using PolyBound.prod
      (F := fun i : Fin a => fun x : ℝ => (x:ℂ)+((r.val+b+1+i.val:ℕ):ℂ))
      (fun i => PolyBound.parameter.add (PolyBound.const _))
  simpa using PolyBound.prod (F := fun r : Fin s => fun x : ℝ => ∏ i : Fin a,
      ((x:ℂ)+((r.val+b+1+i.val:ℕ):ℂ))) h

lemma at_nat (s a b t : ℕ) :
    (block s a b (t:ℝ):ℂ) = (a.factorial:ℂ)^s *
      ∏ r ∈ range s, ((t+r+b+a).choose a:ℂ) := by
  rw [complex_block]
  have h (r : ℕ) : (∏ i ∈ range a, (((t:ℝ):ℂ)+((r+b+1+i:ℕ):ℂ))) =
      (a.factorial:ℂ) * ((t+r+b+a).choose a:ℂ) := by
    rw [← Nat.cast_mul,← Nat.ascFactorial_eq_factorial_mul_choose,Nat.ascFactorial_eq_prod_range,
      Nat.cast_prod]
    apply prod_congr rfl
    intro i _
    push_cast
    ring
  simp only [h,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range]

lemma card_identity [NeZero d] (ha : a ≤ d) (s : ℕ) :
    ∀ᶠ t : ℕ in atTop,
      ((rectangleCard ha (t+s):ℂ) / (rectangleCard ha t:ℂ)) * (block s a 0 (t:ℝ):ℂ) =
        (block s a (d-a) (t:ℝ):ℂ) := by
  filter_upwards [large_card_ratio ha s] with t ht
  rw [ht,at_nat,at_nat,Finset.prod_div_distrib]
  simp only [add_zero,add_assoc,Nat.sub_add_cancel ha]
  have hn : (∏ r ∈ range s, ((t+(r+a)).choose a:ℂ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro r _
    exact_mod_cast (Nat.choose_pos (by omega : a ≤ t+(r+a))).ne'
  field_simp

end Cells


end Kpz.Profile.Scatter
