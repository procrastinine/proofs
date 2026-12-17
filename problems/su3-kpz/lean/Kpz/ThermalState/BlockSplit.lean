import Kpz.ThermalState.BlockProduct

/-!
# Locating the block containing the first observed site

A block either ends before the observation or reaches it. Iterating
over the former blocks gives a scalar renewal factor for the prefix.
What remains begins with a single block containing the first
nontrivial site of the observation window.
-/

noncomputable section
open Finset Filter Topology
namespace Kpz.ThermalState.Block

/-- Exchange the order of summation on an integer triangle. -/
theorem triangle (n : ℕ) (f : ℕ → ℕ → ℂ) :
    ∑ i ∈ range n, ∑ j ∈ range (n-i), f i j =
      ∑ j ∈ range n, ∑ i ∈ range (n-j), f i j := by
  have he (i : ℕ) : range (n-i) = (range n).filter fun j => i+j < n := by
    ext j
    rw [mem_range, mem_filter, mem_range]
    omega
  simp_rw [he, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [Nat.add_comm i]

namespace Law
variable (L : Law)

theorem recurrence (n : ℕ) :
    L.u (n+1) = ∑ i ∈ range (n+1), L.w i * L.u (n-i) := by
  rw [L.step, sum_range_succ, Nat.sub_self, L.start, mul_one, add_comm]

theorem solution {f g : ℕ → ℂ}
    (hf : ∀ n, f n = g n + ∑ i ∈ range n, (L.w i:ℂ)*f (n-i-1)) (n : ℕ) :
    f n = ∑ j ∈ range (n+1), (L.u (n-j):ℂ) * g j := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [hf, sum_range_succ, Nat.sub_self, L.start, Complex.ofReal_one, one_mul, add_comm]
    refine congrArg (· + g n) ?_
    calc
      _ = ∑ i ∈ range n, ∑ j ∈ range (n-i),
          (L.w i:ℂ) * ((L.u (n-i-1-j):ℂ) * g j) := by
        refine sum_congr rfl fun i hi => ?_
        have h := mem_range.mp hi
        rw [ih _ (by omega), show n-i-1+1 = n-i by omega, Finset.mul_sum]
      _ = _ := by
        rw [triangle]
        refine sum_congr rfl fun j hj => ?_
        have h := mem_range.mp hj
        have he : L.u (n-j) = ∑ i ∈ range (n-j), L.w i * L.u (n-j-1-i) := by
          simpa only [show n-j-1+1 = n-j by omega] using L.recurrence (n-j-1)
        rw [he, Complex.ofReal_sum, Finset.sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [Complex.ofReal_mul, mul_assoc, show n-i-1-j = n-j-1-i by omega]

end Law

open Kpz.Setting
variable {d : ℕ} [NeZero d] (η : Bond d) (β : ℝ) (S : Scale (Z η β))

/-- The first block begins `l` sites before the observation and reaches
its first site. There are `n` more available sites after that site. -/
def marked (x : Word d) (l n : ℕ) :=
  ∑ j ∈ range (n+1), part η β S x l (l+j) *
    total η β S (skip x (j+1)) 0 (n-j)

theorem split_first (x : Word d) (l n : ℕ) :
    total η β S x l (l+n+1) = marked η β S x l n +
      ∑ j ∈ range l, ((law η β S).w j:ℂ) * total η β S x (l-j-1) (l-j-1+n+1) := by
  rw [total_step, Nat.add_assoc, sum_range_add, add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine sum_congr rfl fun j _ => ?_
    rw [show l+j+1-l = j+1 by omega, show l-(l+j+1) = 0 by omega,
      show l+n-(l+j) = n-j by omega]
  · refine sum_congr rfl fun j hj => ?_
    have h := mem_range.mp hj
    rw [part_outside _ _ _ _ h, show j+1-l = 0 by omega, skip_zero,
      show l-(j+1) = l-j-1 by omega, show l+n-j = l-j-1+n+1 by omega]

theorem split_product (x : Word d) (l n : ℕ) :
    total η β S x l (l+n+1) = ∑ j ∈ range (l+1),
      ((law η β S).u (l-j):ℂ) * marked η β S x j n :=
  (law η β S).solution (f := fun j => total η β S x j (j+n+1))
    (g := fun j => marked η β S x j n) (fun k => split_first η β S x k n) l

end Kpz.ThermalState.Block
