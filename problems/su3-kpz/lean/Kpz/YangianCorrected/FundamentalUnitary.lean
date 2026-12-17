import Kpz.YangianCorrected.ReversedSeries

/-!
# Unitarity of the fundamental series on the imaginary axis

Taking the adjoint of each coefficient changes the sign of level one.
Uniqueness identifies the resulting intertwiner with the inverse at
the reflected spectral point.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Fundamental

open Axis Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type*} [Ring A]

open Finset
variable [StarRing A] {q j : Triple A} {M : ℕ → Block A}

def opp : Axis → Axis
  | e => f
  | f => e
  | h => h

theorem opp_inv (i : Axis) : opp (opp i) = i := by cases i <;> rfl

structure Compact (q j : Triple A) : Prop where
  zero : ∀ i, star (q i) = q (opp i)
  one : ∀ i, star (j i) = -j (opp i)

theorem scalar_adj (x : A) : (scalar x)ᴴ = scalar (star x) := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [scalar]

theorem sharp_adj (M : Block A) : (sharp M)ᴴ = sharp (Mᴴ) := by
  ext i k
  rw [sharp_apply,sharp_apply]
  fin_cases i <;> fin_cases k <;> simp

theorem T_adj (i : Axis) : (T (A:=A) i)ᴴ = T (opp i) := by
  ext k l
  cases i <;> fin_cases k <;> fin_cases l <;> simp [T,opp]

theorem Compact.total_adj (hc : Compact q j) (i : Axis) :
    (total q i)ᴴ = total q (opp i) := by
  rw [total,Pi.add_apply,Pi.add_apply,conjTranspose_add,T_adj,lift,scalar_adj,hc.zero,lift]

theorem Compact.twist_adj (hc : Compact q j) (i : Axis) :
    (twist T (lift q) i)ᴴ = -twist T (lift q) (opp i) := by
  have hh (i k) : (T i * lift q k)ᴴ = T (opp i) * lift q (opp k) := by
    rw [conjTranspose_mul,T_adj,lift,scalar_adj,hc.zero,lift]
    exact (separate q).symm.mul _ _
  cases i <;> simp only [twist,opp,two_mul,conjTranspose_add,conjTranspose_sub,hh] <;> abel

theorem Compact.plus_adj (hc : Compact q j) (i : Axis) :
    (plus q j i)ᴴ = minus q (-j) (opp i) := by
  rw [plus,Pi.add_apply,conjTranspose_add,hc.twist_adj,minus,Pi.sub_apply,sub_eq_add_neg,
    lift,scalar_adj,hc.one,lift,Pi.neg_apply]

theorem Compact.minus_adj (hc : Compact q j) (i : Axis) :
    (minus q j i)ᴴ = plus q (-j) (opp i) := by
  rw [minus,Pi.sub_apply,conjTranspose_sub,hc.twist_adj,sub_neg_eq_add,plus,Pi.add_apply,
    lift,scalar_adj,hc.one,lift,Pi.neg_apply]

def adjoint (M : ℕ → Block A) (n : ℕ) := (M n)ᴴ

theorem adjoint_product (M N : ℕ → Block A) :
    adjoint (convolution M N) = convolution (adjoint N) (adjoint M) := by
  funext n
  simp only [convolution,adjoint,conjTranspose_sum,conjTranspose_mul]
  conv_lhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.add_sub_cancel,Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hi))]

theorem adjoint_delta : adjoint (delta (Block A)) = delta (Block A) := by
  funext k
  cases k <;> simp [delta,adjoint]

variable [Algebra ℂ A] [StarModule ℂ A]

theorem adjoint_dual (M : ℕ → Block A) : adjoint (dual M) = dual (adjoint M) := by
  funext n
  rw [adjoint,dual,dual,sharp_adj]
  cases n <;> simp [shift,adjoint,conjTranspose_sum,conjTranspose_smul]

theorem Solution.adjoint_solution (hm : Solution q j M) (hc : Compact q j) :
    Solution q (-j) (adjoint M) := by
  refine ⟨⟨by simp [adjoint,hm.base],?_,?_⟩,?_⟩
  · intro n i
    have ht := congrArg Matrix.conjTranspose (hm.invariant n (opp i))
    rw [Ring.lie_def,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,hc.total_adj,
      opp_inv,conjTranspose_zero,sub_eq_zero] at ht
    rw [Ring.lie_def,sub_eq_zero,adjoint,ht]
  · intro n
    funext i
    have ht := congrArg Matrix.conjTranspose (congrFun (hm.intertwines n) (opp i))
    have hl : (lag M n)ᴴ = lag (adjoint M) n := by cases n <;> simp [lag,adjoint]
    simp only [error,solved,applyPair,Pi.add_apply,Pi.zero_apply,conjTranspose_add,
      conjTranspose_sub,conjTranspose_mul,hc.plus_adj,hc.minus_adj,T_adj,opp_inv,
      conjTranspose_zero,hl] at ht
    simp only [error,solved,applyPair,Pi.add_apply,Pi.zero_apply,adjoint]
    linear_combination (norm := abel) -ht
  · intro n
    have ht := congrArg adjoint hm.dual_inverse
    rw [adjoint_product,adjoint_dual,adjoint_delta] at ht
    exact congrFun ht n

theorem Solution.unitary (hm : Solution q j M) (hc : Compact q j) :
    convolution (dilate (-1) (adjoint M)) M = delta (Block A) := by
  have hh := (hm.adjoint_solution hc).unique hm.negative
  have ht : dilate (-1) (adjoint M) = dual M := by
    funext n
    rw [hh,dilate_dilate,neg_one_mul,neg_neg,dilate,one_pow,one_smul]
  rw [ht,hm.dual_inverse]

end Fundamental
end Kpz.Yangian.Corrected
