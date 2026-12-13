module

public import Quench.Three.Fusion.Ring

/-!
# A quarter-turn of the auxiliary plane

Shifting by three units of the spectral parameter exchanges numerator
and denominator of a tangent. Over the rational parameter this acts by
conjugation with a fixed quarter-turn and multiplication by a scalar on
each site.
-/

@[expose] public section
noncomputable section

open Finset Matrix
namespace Quench.Potts.Three

variable {K : Type*} [Field K] [CharZero K] {x : K} {n : ℕ}

omit [CharZero K] in
theorem block_scale (u r c : K) (a b : Colour) :
    block (c*u) (c*r) a b = c^2 • block u r a b := by
  by_cases h : a = b
  · simp [h, block]
  ext i j
  simp only [block, ite_eq_right h, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  ring

set_option maxHeartbeats 2400000 in
theorem block_turn (x : K) (a b : Colour) :
    block (x-1) (1+x) a b =
      -(1/3 : K) • (unturn * block (3+x) (3-x) a b * turn) := by
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, unturn] <;>
    norm_num [turn, block, g, dual] <;> ring

/-- The square of the triple-angle tangent in the parameter x. -/
def tangentSq (x : K) : K :=
  x^2 * ((3+x)*(3-x))^2 / (27 * ((1+x)*(1-x))^2)

theorem forward_turn (hp : 3 + x ≠ 0) (hm : 3 - x ≠ 0)
    (h : 1 - x ≠ 0) (hp' : 1 + x ≠ 0) (a b : Colour) :
    block (forward (-x)) (forward x) a b =
      -tangentSq x • (unturn * block (shifted (-x)) (shifted x) a b * turn) := by
  let c := 2*x/(3*((1+x)*(1-x)))
  let d := -2/((3+x)*(3-x))
  have h₁ : forward (-x) = c*(x-1) := by
    simp only [forward, c, sub_neg_eq_add]
    field_simp
    ring
  have h₂ : forward x = c*(1+x) := by unfold forward c; field_simp
  have h₃ : shifted (-x) = d*(3+x) := by
    simp only [shifted, d, ← sub_eq_add_neg]
    field_simp
  have h₄ : shifted x = d*(3-x) := by unfold shifted d; field_simp
  have he : c^2 * -(1/3 : K) = -tangentSq x * d^2 := by
    unfold c d tangentSq
    field_simp
    ring
  rw [h₁, h₂, h₃, h₄, block_scale, block_scale, block_turn, smul_smul,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, he]

theorem ring_turn (hn : 0 < n) (hp : 3 + x ≠ 0) (hm : 3 - x ≠ 0)
    (h : 1 - x ≠ 0) (hp' : 1 + x ≠ 0) :
    remainder Colour n (forward (-x)) (forward x) =
      ((-1 : K)^n * tangentSq x ^ n) • remainder Colour n (shifted (-x)) (shifted x) := by
  ext a b
  rw [Matrix.smul_apply, smul_eq_mul, block_trace hn (forward_inv hp' h),
    block_trace hn (shifted_inv hp hm)]
  simp only [forward_turn hp hm h hp', ringProduct_smul, prod_const, card_univ,
    Fintype.card_fin, trace_smul, smul_eq_mul, ← mul_pow, neg_one_mul]
  congr 1
  exact ringProduct_restrict hn _ _ unturn turn turn_unturn (fun _ => rfl)

end Quench.Potts.Three
end
