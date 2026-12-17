import Kpz.YangianCorrected.Convolution

/-!
# Reversing a fundamental series

Changing the sign of level one interchanges the two coproducts.
The corresponding normalized series is the inverse at the negative
spectral parameter.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Fundamental

open Axis Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type*} [Ring A]

open Finset
variable [Algebra ℂ A] {q j : Triple A} {M : ℕ → Block A}

omit [Algebra ℂ A] in
theorem sharp_sharp (X : Block A) : sharp (sharp X) = X := by
  ext i j
  rw [sharp_apply,sharp_apply]
  fin_cases i <;> fin_cases j <;> simp

theorem sharp_smul (z : ℂ) (X : Block A) : sharp (z • X) = z • sharp X := by
  ext i j
  rw [sharp_apply,sharp_apply]
  fin_cases i <;> fin_cases j <;> simp

omit [Algebra ℂ A] in
theorem sharp_sum {ι : Type*} (s : Finset ι) (f : ι → Block A) :
    sharp (∑ i ∈ s, f i) = ∑ i ∈ s, sharp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sharp_zero]
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi,sharp_add,ih]

theorem shift_sharp (z : ℂ) (M : ℕ → Block A) (n : ℕ) :
    shift z (fun k => sharp (M k)) n = sharp (shift z M n) := by
  cases n <;> simp only [shift,sharp_sum,sharp_smul]

theorem Invariant.smul {X : Block A} (hx : Invariant q X) (z : ℂ) : Invariant q (z • X) := by
  intro i
  rw [Ring.lie_def,mul_smul_comm,smul_mul_assoc,← smul_sub,← Ring.lie_def,hx i,smul_zero]

theorem inverse_dual (M : ℕ → Block A) :
    dual (dilate (-1) (dual M)) = dilate (-1) M := by
  funext n
  have ht := dilate_shift (-1) 2 (dual M) n
  rw [neg_one_mul] at ht
  rw [dual,← ht,dilate,sharp_smul]
  change _ • sharp (shift _ (fun k => sharp (shift (-2) M k)) _) = _
  rw [shift_sharp,sharp_sharp,shift_twice,add_neg_cancel,shift_zero]
  rfl

omit [Algebra ℂ A] in
theorem actions_neg (q j : Triple A) (i : Axis) :
    plus q (-j) i = -minus q j i ∧ minus q (-j) i = -plus q j i := by
  have hn (x : A) : scalar (-x) = -scalar x := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [scalar]
  simp only [plus,minus,Pi.add_apply,Pi.sub_apply,lift,Pi.neg_apply,hn]
  constructor <;> abel

theorem Solution.dual_base (hm : Solution q j M) : dual M 0 = 1 := by
  rw [dual,shift,hm.base,sharp_one]

theorem Solution.dual_equation (hm : Solution q j M) (n : ℕ) (i : Axis) :
    reversed q j (dual M) i n = 0 := by
  have he (k : ℕ) : defect q j M i k = 0 := congrFun (hm.intertwines k) i
  rw [reverse_defect (fun k _ => hm.invariant k) (fun k _ => he k),he,sharp_zero]

theorem Solution.dual_inverse (hm : Solution q j M) :
    convolution (dual M) M = delta (Block A) :=
  convolution_inverse hm.base (funext hm.normalized)

theorem Solution.negative (hm : Solution q j M) :
    Solution q (-j) (dilate (-1) (dual M)) := by
  refine ⟨⟨by rw [dilate,pow_zero,one_smul,hm.dual_base],?_,?_⟩,?_⟩
  · intro n
    exact (shift_invariant (M:=M) (n:=n) (fun k _ => hm.invariant k) (-2)).sharp.smul _
  · intro n
    cases n with
    | zero =>
      rw [lag,dilate,pow_zero,one_smul,hm.dual_base,error_one]
    | succ n =>
      funext i
      have hh := hm.dual_equation (n+1) i
      simp only [reversed,Ring.lie_def,lag] at hh
      simp only [error,solved,applyPair,Pi.add_apply,Pi.zero_apply,lag,dilate,
        (actions_neg q j i).1,(actions_neg q j i).2,neg_mul,mul_neg,mul_smul_comm,
        smul_mul_assoc,pow_succ,neg_smul]
      linear_combination (norm := module) -((-1:ℂ)^n) • hh
  · intro n
    rw [determinant,inverse_dual,← dilate_product,hm.dual_inverse,dilate_delta]

end Fundamental
end Kpz.Yangian.Corrected
