import Kpz.YangianCorrected.FundamentalSeries

/-!
# The spin and the corrected charge in the logarithm

The expansion through second order follows from the intertwining
equation on a doublet, the determinant and covariance. Both orders
are exact even for reducible physical spaces.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Fundamental

open Axis Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type*} [Ring A]

variable {q j : Triple A} {M : ℕ → Block A}

def symbol (q : Triple A) : Block A := !![q h,2*q f;2*q e,-q h]

theorem symbol_trace (q : Triple A) : tr (symbol q) = 0 := by simp [tr,symbol]

theorem symbol_lie (q : Triple A) (i : Axis) :
    ⁅T (A:=A) i,symbol q⁆ = 2 * twist T (lift q) i := by
  ext a b
  cases i <;> simp only [e_lie,f_lie,h_lie,twist,two_mul] <;>
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two] <;>
    fin_cases a <;> fin_cases b <;> simp [symbol,lift,T,scalar,two_mul]
  abel

theorem symbol_covariant (hj : Covariant q j) (i : Axis) :
    ⁅lift j i,symbol q⁆ = -⁅T (A:=A) i,symbol j⁆ := by
  ext a b
  rw [lift,scalar_comm]
  cases i <;> simp only [e_lie,f_lie,h_lie,Matrix.neg_apply] <;>
    fin_cases a <;> fin_cases b <;>
    simp [symbol,two_mul,lie_add,lie_neg,hj.flip.ee,hj.flip.ef,hj.flip.eh,hj.flip.fe,
      hj.flip.ff,hj.flip.fh,hj.flip.he,hj.flip.hf,hj.flip.hh]

variable [Algebra ℂ A]

theorem central_traceless {X : Block A} (h : ∀ i, ⁅T (A:=A) i,X⁆ = 0) (ht : tr X = 0) :
    X = 0 := by
  have he := central h
  have hh : 2 * X 0 0 = 2 * 0 := by rw [← trace_scalar,← he,ht,mul_zero]
  exact he.trans (by rw [twice_cancel hh,scalar_zero])

theorem Solution.first_trace (hm : Solution q j M) : tr (M 1) = 0 := by
  have he := hm.normalized 1
  simp [determinant,convolution,Finset.sum_range_succ,hm.base,dual,shift,sharp_one,delta] at he
  rw [sharp,sub_add_cancel] at he
  exact congrArg (fun X : Block A => X 0 0) he

theorem Solution.first_symbol (hm : Solution q j M) : M 1 = -symbol q := by
  apply eq_neg_iff_add_eq_zero.mpr
  refine central_traceless ?_ (by rw [tr_add,hm.first_trace,symbol_trace,add_zero])
  intro i
  have he := congrFun (hm.intertwines 1) i
  simp only [error,solved,applyPair,Pi.add_apply,Pi.zero_apply,lag,hm.base,plus,minus,
    Pi.sub_apply] at he
  rw [lie_add,symbol_lie]
  linear_combination (norm := (simp only [Ring.lie_def]; noncomm_ring)) he

theorem Solution.second_trace (hm : Solution q j M) : 2 * tr (M 2) = tr (M 1 * M 1) := by
  have he := hm.normalized 2
  have hh : sharp (M 1) = -M 1 := by rw [sharp,hm.first_trace,scalar_zero,zero_sub]
  have hs : dual M 2 = sharp (M 2) + 2 * M 1 := by
    have ht : shift (-2) M 2 = M 2 - 2 * M 1 := by
      simp [shift,Finset.sum_range_succ,two_mul,two_smul]
      module
    rw [dual,ht,sharp_sub,two_mul,sharp_add,hh]
    abel
  have hu : dual M 1 = -M 1 := by simpa [dual,shift] using hh
  rw [determinant,convolution] at he
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.sub_zero,
    show 2-1=1 by rfl,Nat.sub_self,hm.base,hs,hu,delta,one_mul,mul_neg] at he
  have hz : dual M 0 = 1 := by rw [dual,shift,hm.base,sharp_one]
  rw [hz,mul_one,sharp] at he
  have ht : scalar (tr (M 2)) = M 1 * M 1 - 2 * M 1 := by linear_combination (norm := abel) he
  rw [← trace_scalar,ht,tr_sub,two_mul (M 1),tr_add,hm.first_trace,zero_add,sub_zero]

theorem Solution.second_symbol (hm : Solution q j M) (hj : Covariant q j) :
    2 * M 2 - M 1 * M 1 = -(2 * symbol j) := by
  apply eq_neg_iff_add_eq_zero.mpr
  apply central_traceless
  · intro i
    have he := congrFun (hm.intertwines 2) i
    simp only [error,solved,applyPair,Pi.add_apply,Pi.zero_apply,lag,hm.first_symbol,plus,minus,
      Pi.sub_apply] at he
    rw [hm.first_symbol,neg_mul,mul_neg,neg_neg]
    linear_combination (norm := (simp only [Ring.lie_def]; noncomm_ring))
      2 * he - symbol_lie q i * symbol q - symbol q * symbol_lie q i +
      2 * symbol_covariant hj i
  · rw [tr_add,tr_sub,two_mul,two_mul,tr_add,tr_add,symbol_trace,← two_mul,hm.second_trace]
    abel

end Fundamental
end Kpz.Yangian.Corrected
