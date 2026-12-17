import Kpz.YangianCorrected.JointAction
import Kpz.YangianCorrected.ReversedSeries

/-!
# Factorization of the normalized series

Disjointness makes the adjugate multiplicative in reverse order.
Consequently a product passing through independent factors preserves
unit determinant, and uniqueness identifies it with the original series.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Fundamental

open Axis Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type*} [Ring A]

open Finset
variable [Algebra ℂ A] {q j p l : Triple A} {M N : ℕ → Block A}

def Separate (M N : ℕ → Block A) :=
  ∀ m n a b c d, M m a b * N n c d = N n c d * M m a b

omit [Algebra ℂ A] in
theorem Separate.flip (h : Separate M N) : Separate N M :=
  fun m n a b c d => (h n m c d a b).symm

theorem Solution.passive (hm : Solution q j M) (hp : Apart q p) (hj : Apart j p) :
    Passive M p := by
  intro n i
  exact sub_eq_zero.mpr (hm.transport hm (hp.symm.mul i) (hj.symm.mul i) n)

theorem Passive.separate (hn : Solution p l N) (hp : Passive M p) (hl : Passive M l) :
    Separate M N := by
  intro m n a b c d
  have h (q) (h : Passive M q) (i) : M m a b * q i = q i * M m a b :=
    (sub_eq_zero.mp (h.lifted m i a b)).symm
  have he := hn.transport hn (h p hp) (h l hl) n
  exact (scalar_mul _ _ _ _).symm.trans ((congrArg (fun X : Block A => X c d) he).trans
    (mul_scalar _ _ _ _))

theorem Solution.separated (hm : Solution q j M) (hn : Solution p l N)
    (a : Apart q p) (b : Apart q l) (c : Apart j p) (d : Apart j l) : Separate M N :=
  Passive.separate hn (hm.passive a c) (hm.passive b d)

theorem Separate.shift_left (h : Separate M N) (z : ℂ) : Separate (shift z M) N := by
  intro m n a b c d
  cases m <;> simp only [shift,Matrix.sum_apply,Matrix.smul_apply,sum_mul,mul_sum,
    smul_mul_assoc,mul_smul_comm,h _ _ _ _ _ _]

theorem Separate.shifted (h : Separate M N) (z : ℂ) : Separate (shift z M) (shift z N) :=
  ((h.shift_left z).flip.shift_left z).flip

omit [Algebra ℂ A] in
theorem sharp_product {X Y : Block A} (h : ∀ a b c d, X a b * Y c d = Y c d * X a b) :
    sharp (X*Y) = sharp Y * sharp X := by
  ext i k
  rw [sharp_apply,sharp_apply,sharp_apply]
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases k <;> simp [h] <;> abel

theorem Separate.dual_product (h : Separate M N) :
    dual (convolution M N) = convolution (dual N) (dual M) := by
  funext n
  rw [dual,shift_product,convolution,convolution,sharp_sum]
  conv_rhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.add_sub_cancel,Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hi)),
    sharp_product (h.shifted _ i (n-i)),dual,dual]

theorem Separate.determinant_product (h : Separate M N) :
    determinant (convolution M N) = convolution M (convolution (determinant N) (dual M)) := by
  rw [determinant,h.dual_product,convolution_assoc,determinant,convolution_assoc]

theorem Solution.determinant_cancel (hn : Solution p l N) (h : Separate M N) :
    determinant (convolution M N) = determinant M := by
  rw [h.determinant_product,show determinant N = delta _ from funext hn.normalized,
    convolution_left,determinant]

theorem Solution.combine (hm : Solution q j M) (hn : Solution p l N)
    (a : Apart q p) (b : Apart q l) (c : Apart j p) (d : Apart j l) :
    Solution (q+p) (joint q j p l) (convolution M N) := by
  refine ⟨hm.toIntertwiner.combine hn.toIntertwiner a (hm.passive a c) (hm.passive b d)
    (hn.passive a.symm b.symm) (hn.passive c.symm d.symm),?_⟩
  rw [hn.determinant_cancel (hm.separated hn a b c d)]
  exact hm.normalized

theorem Solution.factor (hs : Solution (q+p) (joint q j p l) M)
    (hq : Solution q j (series q j)) (hp : Solution p l (series p l))
    (a : Apart q p) (b : Apart q l) (c : Apart j p) (d : Apart j l) :
    M = convolution (series q j) (series p l) := hs.unique (hq.combine hp a b c d)

end Fundamental
end Kpz.Yangian.Corrected
