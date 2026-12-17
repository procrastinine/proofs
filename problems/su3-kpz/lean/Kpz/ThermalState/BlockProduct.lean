import Kpz.ThermalState.BlockTensor

/-!
# Exact finite-volume product formula

The unnormalized expectation of a product observable is a sum over
the first block. Dividing by the bulk growth factor puts the length
probabilities in this formula. The free Gibbs expectation results
from conditioning the renewal process to end at the right boundary.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

variable (η : Bond d) (β : ℝ) (S : Scale (Z η β))

/-- The Gibbs product weighted by the probability of a renewal at the
right endpoint. -/
def total (x : Word d) (l n : ℕ) : ℂ :=
  ((law η β S).u n : ℂ) * gibbs (η.HZ 0 n) β (word x l n)

/-- Product of a length probability and the expectation on that block. -/
def part (x : Word d) (l j : ℕ) : ℂ :=
  ((law η β S).w j : ℂ) * average η β x l j

/-- The exponential normalization on a nonempty block. -/
def factor (n : ℕ) : ℂ := ((activity η β / S.Λ^(n+1) : ℝ) : ℂ)

theorem total_zero (x : Word d) (l : ℕ) : total η β S x l 0 = 1 := by
  rw [total, Law.start, Complex.ofReal_one, one_mul, word_one _ (Nat.zero_le l),
    gibbs_one _ _ (η.HZ_conjTranspose _ _)]

theorem total_of_identity {x : Word d} (hx : Stops x 0) (l n : ℕ) :
    total η β S x l n = ((law η β S).u n : ℂ) := by
  rw [total, hx.identity, gibbs_one _ _ (η.HZ_conjTranspose _ _), mul_one]

theorem part_outside (x : Word d) {l j : ℕ} (hj : j < l) :
    part η β S x l j = ((law η β S).w j : ℂ) := by
  rw [part, average_one η β x hj, mul_one]

theorem total_eq (x : Word d) (l n : ℕ) :
    total η β S x l (n+1) = factor η β S n * uncut η β x l n := by
  rw [total, factor, uncut_eq, ← mul_assoc, ← Complex.ofReal_mul]
  change ((activity η β * Z η β (n+1) / S.Λ^(n+1):ℝ):ℂ) * _ = _
  rw [div_mul_eq_mul_div]

theorem part_eq (x : Word d) (l n : ℕ) :
    part η β S x l n = factor η β S n * singleValue η β x l n := by
  rw [part, factor, singleValue_eq, ← mul_assoc, ← Complex.ofReal_mul]
  change ((activity η β * mass η β n / S.Λ^(n+1):ℝ):ℂ) * _ = _
  rw [div_mul_eq_mul_div]

theorem factor_split {j k : ℕ} (h : j+1+k = n) :
    factor η β S n * (activity η β : ℂ) = factor η β S j * factor η β S k := by
  rw [factor, factor, factor, ← Complex.ofReal_mul, ← Complex.ofReal_mul, div_mul_div_comm,
    ← pow_add, show j+1+(k+1) = n+1 by omega, div_mul_eq_mul_div]

theorem total_summand (x : Word d) (l : ℕ) {j : ℕ} (h : j < n) :
    factor η β S n * (activity η β : ℂ) *
      ntr (density η β n (activity η β) j * tailWeight η β n j * word x l (n+1)) =
    part η β S x l j * total η β S (skip x (j+1-l)) (l-(j+1)) (n-j) := by
  let k := n-j-1
  have he : j+1+k = n := by unfold k; omega
  rw [trace_first η β x l he, factor_split η β S he, show n-j = k+1 by omega,
    total_eq, part_eq]
  ring

/-- Sum over the first block, with the remaining word shifted to the
right edge of that block. The last term includes an empty remainder. -/
theorem total_step (x : Word d) (l n : ℕ) :
    total η β S x l (n+1) = ∑ j ∈ range (n+1),
      part η β S x l j * total η β S (skip x (j+1-l)) (l-(j+1)) (n-j) := by
  rw [total_eq, uncut, decompose, Matrix.add_mul, ntr_add, ← Complex.coe_smul,
    Matrix.smul_mul, ntr_smul, Finset.sum_mul, ntr_sum, mul_add, ← mul_assoc,
    Finset.mul_sum, sum_range_succ, Nat.sub_self, total_zero, mul_one, add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact sum_congr rfl fun _ hj => total_summand η β S x l (mem_range.mp hj)
  · exact (part_eq η β S x l n).symm

end Kpz.ThermalState.Block
