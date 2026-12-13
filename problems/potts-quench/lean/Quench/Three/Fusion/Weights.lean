module

public import Quench.Three.Fusion.Tensor

/-!
# Rational weights for the three-state fusion identity

For x = √3 tan(π(t−1/2)/6), the arguments of the two inversion
remainders are t+5/2 and t+7/2. Express the weights as rational
functions of x and recover the two polynomial matrices used in the
auxiliary trace.
-/

@[expose] public section
noncomputable section

open Finset Matrix
namespace Quench.Potts.Three

variable {K : Type*} [Field K] [CharZero K]

def forward (x : K) : K := 2*x / (3*(1-x))
def shifted (x : K) : K := -2/(3+x)
def next (x : K) : K := -(3-x)/6
def back (x : K) : K := -(3-x)/(3*(1-x))

variable {x : K}

theorem forward_inv (hp : 1 + x ≠ 0) (hm : 1 - x ≠ 0) :
    forward (-x) + forward x = -3 * forward (-x) * forward x := by
  simp only [forward, sub_neg_eq_add]
  field_simp
  ring

theorem shifted_inv (hp : 3 + x ≠ 0) (hm : 3 - x ≠ 0) :
    shifted (-x) + shifted x = -3 * shifted (-x) * shifted x := by
  simp only [shifted, ← sub_eq_add_neg]
  field_simp
  ring

theorem next_inv (hm : 1 - x ≠ 0) :
    back x + next x = -3 * back x * next x := by
  unfold back next
  field_simp
  ring

theorem R_auxiliary (hp : 1 + x ≠ 0) (a b : Colour) :
    R x a b = (12*(1+x)^2) • auxiliary (forward (-x)) (next x) a b := by
  ext i j
  simp only [R, auxiliary, entry, Fintype.card_fin, Nat.cast_ofNat,
    Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, forward, next,
    sub_neg_eq_add, eq_comm]
  field_simp
  ring

theorem term_tensor (hp : 3 + x ≠ 0) (hm : 3 - x ≠ 0) (h : 1 - x ≠ 0)
    (a b c : Colour) (i j : Pair) :
    term x a b c i j = denom x *
      tensor (block (shifted (-x)) (shifted x) a c)
             (block (back x) (next x) c b) i j := by
  by_cases hac : a = c
  · subst c
    simp [term, tensor, block]
  by_cases hcb : c = b
  · subst c
    simp [term, tensor, block]
  simp only [term, ite_eq_right (not_or.mpr ⟨Ne.symm hac, hcb⟩), tensor,
    Matrix.of_apply, block, ite_eq_right hac, ite_eq_right hcb, denom, shifted, back,
    next, ← sub_eq_add_neg]
  field_simp
  ring

theorem D_joined (hp : 3 + x ≠ 0) (hm : 3 - x ≠ 0) (h : 1 - x ≠ 0)
    (a b : Colour) :
    D x a b = denom x • joined (shifted (-x)) (shifted x) (back x) (next x) a b := by
  ext i j
  simp only [D, Matrix.of_apply, joined, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
    mul_sum, term_tensor hp hm h]

end Quench.Potts.Three
end
