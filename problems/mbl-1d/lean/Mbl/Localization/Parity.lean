module

public import Mbl.Memory.Ising

/-!
# Parity strings on a chain of spins

Order the sites by integer positions. Multiplying the ordinary spin
lowering operator by the parity of all spins to its left turns commuting
spin flips into anticommuting operators. Only the signs strictly between
the endpoints can remain in a product of two such strings.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Finset Mbl.Memory.Ising

namespace Spin

variable {I : Type*} {p : I → ℤ} {i j : I}

/-- A factor of minus one for each occupied site. -/
def mark (x : Bits I) (k : I) : ℂ := if x k then -1 else 1

theorem mark_sq (x : Bits I) (k : I) : mark x k * mark x k = 1 := by
  unfold mark
  split <;> norm_num

theorem mark_star (x : Bits I) (k : I) : star (mark x k) = mark x k := by
  unfold mark
  split <;> simp

section

variable [DecidableEq I]

theorem mark_flip (i : I) (x : Bits I) : mark (flip i x) i = -mark x i := by
  cases h : x i <;> simp [mark, h]

theorem mark_other (h : j ≠ i) (x : Bits I) : mark (flip i x) j = mark x j := by
  simp only [mark, flip_other h]

end

variable [Fintype I]

/-- Sites strictly to the left of a given site. -/
def left (p : I → ℤ) (i : I) : Finset I := Finset.univ.filter fun k => p k < p i

@[simp] theorem mem_left {k : I} : k ∈ left p i ↔ p k < p i := by simp [left]

/-- Parity of the occupied sites strictly to the left of a given site. -/
def parity (p : I → ℤ) (i : I) (x : Bits I) : ℂ := ∏ k ∈ left p i, mark x k

theorem parity_sq (p : I → ℤ) (i : I) (x : Bits I) : parity p i x * parity p i x = 1 := by
  simp only [parity, ← Finset.prod_mul_distrib, mark_sq, Finset.prod_const_one]

theorem parity_star (p : I → ℤ) (i : I) (x : Bits I) : star (parity p i x) = parity p i x := by
  simp only [parity, star_prod, mark_star]

@[simp] theorem parity_zero (i : I) (x : Bits I) : parity (fun _ => 0) i x = 1 := by
  simp [parity, left]

variable [DecidableEq I]

theorem parity_flip_of_le (h : p i ≤ p j) (x : Bits I) :
    parity p i (flip j x) = parity p i x := by
  refine Finset.prod_congr rfl fun k hk => mark_other ?_ x
  intro he
  subst k
  exact (mem_left.mp hk).not_ge h

theorem parity_flip_of_lt (h : p j < p i) (x : Bits I) :
    parity p i (flip j x) = -parity p i x := by
  have he : ∏ k ∈ (left p i).erase j, mark (flip j x) k =
      ∏ k ∈ (left p i).erase j, mark x k :=
    Finset.prod_congr rfl fun k hk => mark_other (Finset.mem_erase.mp hk).1 x
  rw [parity, parity, ← Finset.prod_erase_mul _ _ (mem_left.mpr h),
    ← Finset.prod_erase_mul _ (mark x) (mem_left.mpr h), he, mark_flip, mul_neg]

@[simp] theorem parity_flip_self (p : I → ℤ) (i : I) (x : Bits I) :
    parity p i (flip i x) = parity p i x := parity_flip_of_le le_rfl x

/-- At adjacent sites the two strings differ by just one spin. -/
theorem parity_adjacent (hp : Function.Injective p) (h : p j = p i + 1) (x : Bits I) :
    parity p j x = mark x i * parity p i x := by
  have he : left p j = insert i (left p i) := by
    ext k
    rw [mem_left, Finset.mem_insert, mem_left, ← hp.eq_iff]
    omega
  rw [parity, he, Finset.prod_insert (by simp)]
  rfl

end Spin

end Mbl.Localization
