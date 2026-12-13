import Gacs.SpinProjection

/-!
# A skew generator couples two changes of partial trace

The two factors in the estimate come from subtracting different
projections on the two sides of a matrix element. This saves a power
of the size of the fluctuation near the identity.
-/

open Finset

noncomputable section

namespace Gacs.Depolarization

variable {X P : Type*} [DecidableEq X] [Fintype P]

/-- Real coefficients of a local skew generator in the string basis.
The entry in row `p` and column `q` vanishes unless the support outside
`F` is unchanged and `p` is nontrivial in `F`. -/
structure Turn (s : P → Finset X) where
  F : Finset X
  h : ℝ
  nonneg : 0 ≤ h
  A : P → P → ℝ
  skew : ∀ p q, A p q = -A q p
  support : ∀ p q, A p q ≠ 0 → s q ⊆ s p ∪ F ∧ ¬Disjoint (s p) F
  size : ∀ v : P → ℝ,
    ∑ p, (∑ q, A p q * v q)^2 ≤ (2*h)^2 * ∑ q, (v q)^2

namespace Turn

variable {s : P → Finset X} (d : Turn s)

def apply (v : P → ℝ) (p : P) := ∑ q, d.A p q * v q

def change (v : P → ℝ) (S : Finset X) := ∑ p, part s S v p * d.apply v p

theorem orthogonal (v : P → ℝ) : ∑ p, v p * d.apply v p = 0 := by
  simp only [apply, mul_sum]
  have hr : ∑ p, ∑ q, v p * (d.A p q * v q) = -∑ p, ∑ q, v p * (d.A p q * v q) := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl ?_
    intro i _
    rw [← sum_neg_distrib]
    refine sum_congr rfl ?_
    intro j _
    rw [d.skew j i]
    ring
  linarith

theorem visible (v : P → ℝ) (S : Finset X) (p : P) :
    part s S v p * d.apply v p = part s S v p * d.apply (part s (S ∪ d.F) v) p := by
  by_cases hp : s p ⊆ S
  · congr 1
    refine sum_congr rfl ?_
    intro q _
    by_cases h : d.A p q = 0
    · simp [h]
    have hq := (d.support p q h).1.trans (union_subset_union hp (Subset.refl _))
    simp [part, hq]
  · simp [part, hp]

theorem outside (v w : P → ℝ) (S : Finset X) (p : P) :
    part s (S \ d.F) v p * d.apply w p = 0 := by
  by_cases hp : s p ⊆ S \ d.F
  · have ha (q : P) : d.A p q = 0 := by
      by_contra h
      exact (d.support p q h).2 (subset_sdiff.mp hp).2
    simp [apply, ha]
  · simp [part, hp]

theorem subtract_both (v : P → ℝ) (S : Finset X) :
    d.change v S =
      ∑ p, (part s S v p - part s (S \ d.F) v p) *
        d.apply (part s (S ∪ d.F) v - part s S v) p := by
  have hf (p : P) :
      (part s S v p - part s (S \ d.F) v p) *
          d.apply (part s (S ∪ d.F) v - part s S v) p =
        part s S v p * d.apply v p - part s S v p * d.apply (part s S v) p := by
    rw [sub_mul, d.outside, sub_zero, d.visible v S p, ← mul_sub]
    simp [apply, mul_sub, sum_sub_distrib]
  simp only [hf, sum_sub_distrib, d.orthogonal, sub_zero, change]

theorem crossing (v : P → ℝ) (S : Finset X) :
    d.change v S ^ 2 ≤ (energy s S v - energy s (S \ d.F) v) *
      ((2*d.h)^2 * (energy s (S ∪ d.F) v - energy s S v)) := by
  let x (p : P) := part s S v p - part s (S \ d.F) v p
  let y := part s (S ∪ d.F) v - part s S v
  rw [d.subtract_both]
  apply (sum_mul_sq_le_sq_mul_sq univ x (d.apply y)).trans
  have hx : ∑ p, x p ^ 2 = energy s S v - energy s (S \ d.F) v := nested s v sdiff_subset
  have hy : ∑ p, y p ^ 2 = energy s (S ∪ d.F) v - energy s S v :=
    nested s v subset_union_left
  rw [← hx, ← hy]
  exact mul_le_mul_of_nonneg_left (d.size y) (sum_nonneg fun _ _ => sq_nonneg _)

end Turn

variable {I : Type*} [Fintype I] {s : P → Finset X}

/-- Depolarization damps each Pauli coordinate at its weight. -/
def drift (d : I → Turn s) (v : P → ℝ) (p : P) :=
  -((s p).card : ℝ) * v p + ∑ i, (d i).apply v p

def rate (d : I → Turn s) (v : P → ℝ) (S : Finset X) :=
  2 * (-(∑ x ∈ S, loss s S v x) + ∑ i, (d i).change v S)

theorem rate_eq (d : I → Turn s) (v : P → ℝ) (S : Finset X) :
    2 * ∑ p, part s S v p * drift d v p = rate d v S := by
  rw [rate, total_loss, ← sum_neg_distrib]
  congr 1
  simp only [drift, mul_add, mul_sum, sum_add_distrib]
  have he : ∑ p, part s S v p * (-((s p).card : ℝ) * v p) =
      ∑ p, -((s p).card * (part s S v p)^2) := by
    refine sum_congr rfl ?_
    intro p _
    unfold part
    split <;> ring
  rw [he]
  simp only [Turn.change]
  rw [sum_comm (s := univ) (t := univ) (f := fun p i => part s S v p * (d i).apply v p)]

theorem derivative (d : I → Turn s) (v : ℝ → P → ℝ) {t : ℝ}
    (h : ∀ p, HasDerivAt (fun u => v u p) (drift d (v t) p) t) (S : Finset X) :
    HasDerivAt (fun u => energy s S (v u)) (rate d (v t) S) t := by
  rw [← rate_eq]
  exact energy_deriv s h S

end Gacs.Depolarization
