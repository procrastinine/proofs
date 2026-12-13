module

public import Quench.Three.Fusion.Weights

/-!
# The fusion equation on the physical ring

For three colours the two inversion remainders multiply to the identity
plus an explicit product of physical transfers on even rings. An odd ring
has a minus sign on the second term. No spectral hypotheses are needed.
-/

@[expose] public section
noncomputable section

open Finset Matrix
namespace Quench.Potts.Three

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {x : K}

/-- The cleared auxiliary identity, now with one pair of physical
configurations on the ring. -/
theorem ring_trace (x : K) (a b : Fin n → Colour) :
    (ringProduct fun i => D x (a i) (b i)).trace =
      (-1 : K)^n * (ringProduct fun i => R x (a i) (b i)).trace +
      denom x ^ n * (if a = b then 1 else 0) := by
  have h := fused_trace (List.ofFn fun i => Cell.mk x (a i) (b i))
  simp only [tensorRow, shiftedRow, scalar, List.map_ofFn, Function.comp_def,
    List.length_ofFn] at h
  rw [List.prod_ofFn, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at h
  unfold entry at h
  rw [prod_eq_indicator] at h
  exact h

/-- All denominators are still cleared in this identity of the
configuration-space matrices. -/
theorem ring_cleared (hn : 0 < n) (hp : 3 + x ≠ 0) (hm : 3 - x ≠ 0)
    (h : 1 - x ≠ 0) (hp' : 1 + x ≠ 0) :
    denom x ^ n • (remainder Colour n (shifted (-x)) (shifted x) *
      remainder Colour n (back x) (next x)) =
    (-1 : K)^n • ((12 * (1+x)^2)^n •
      ((transfer Colour (finRotate n) (forward (-x)))ᵀ * transfer Colour (finRotate n) (next x))) +
    denom x ^ n • (1 : Matrix (Fin n → Colour) (Fin n → Colour) K) := by
  ext a b
  have f := ring_trace x a b
  simp only [D_joined hp hm h, R_auxiliary hp', ringProduct_smul, prod_const,
    card_univ, Fintype.card_fin, trace_smul, smul_eq_mul] at f
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    joined_trace hn (shifted_inv hp hm) (next_inv h), transfer_pair hn]
  exact f

/-- The normalization per site of the product of shifted transfers. -/
def factor (x : K) := 12 * (1+x)^2 / denom x

theorem ring_fusion (hn : 0 < n) (hp : 3 + x ≠ 0) (hm : 3 - x ≠ 0)
    (h : 1 - x ≠ 0) (hp' : 1 + x ≠ 0) :
    remainder Colour n (shifted (-x)) (shifted x) * remainder Colour n (back x) (next x) =
      1 + (-1 : K)^n • (factor x ^ n • ((transfer Colour (finRotate n) (forward (-x)))ᵀ *
        transfer Colour (finRotate n) (next x))) := by
  have hd : denom x ^ n ≠ 0 := pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ h))
  have f := ring_cleared hn hp hm h hp'
  rw [add_comm] at f
  refine (smul_right_injective _ hd) ?_
  dsimp only
  rw [f, smul_add, smul_comm (denom x ^ n) ((-1 : K)^n), smul_smul (denom x ^ n), factor, div_pow, mul_div_cancel₀ _ hd]

end Quench.Potts.Three
end
