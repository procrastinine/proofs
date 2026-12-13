module

public import Quench.Potts.RingProduct

/-!
# The mean-zero part of the auxiliary matrix

The mean-zero vectors remain in the original colour space. The matrix
formed from them kills constants and has mean-zero image.
-/

@[expose] public section
noncomputable section

open Finset Matrix
namespace Quench.Potts

variable {K C : Type*} [Field K] [Fintype C] [DecidableEq C]

/-- Projection of the colour vector at a onto the mean-zero subspace. -/
def meanZero (a j : C) : K :=
  (if a = j then 1 else 0) - (Fintype.card C : K)⁻¹

/-- The auxiliary block on the mean-zero space when the two weights
satisfy the inversion identity. -/
def projected (u r : K) (a b : C) : Matrix C C K :=
  if a = b then 0 else Matrix.of fun j k => (Fintype.card C : K) *
    (u * meanZero a j + r * meanZero b j) * (r * meanZero a k + u * meanZero b k)

theorem meanZero_symm (a b : C) : (meanZero a b : K) = meanZero b a := by
  simp only [meanZero, eq_comm]

variable [CharZero K]

theorem sum_meanZero (a : C) : ∑ j, (meanZero a j : K) = 0 := by
  have : Nonempty C := ⟨a⟩
  simp [meanZero, sum_sub_distrib, nsmul_eq_mul]

theorem sum_meanZero_mul (a b : C) :
    ∑ j, (meanZero a j : K) * meanZero b j = meanZero a b := by
  simp only [show ∀ j, (meanZero a j : K) * meanZero b j =
    (if a = j then meanZero b j else 0) - (Fintype.card C : K)⁻¹ * meanZero b j from
      fun j => by rw [meanZero, sub_mul, ite_mul, one_mul, zero_mul],
    sum_sub_distrib, ← mul_sum, sum_meanZero, mul_zero, sub_zero]
  simp [meanZero_symm b a]

end Quench.Potts
end
