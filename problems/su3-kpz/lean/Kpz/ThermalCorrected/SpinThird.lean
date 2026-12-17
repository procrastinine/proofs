import Kpz.ThermalCorrected.SpinSecond

/-!
# Vanishing register trace at cubic order

The invariant third moment is alternating. After contraction, the
two remaining terms form a commutator with the spin Casimir. This
proof allows arbitrary physical multiplicities.
-/

noncomputable section
namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian.Corrected Complex Matrix Kpz.LaxFamily Kpz.ThermalCurrent
open scoped Kronecker
attribute [local instance 100] LieRing.ofAssociativeRing

variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {T : Cartesian (Matrix α α ℂ)} {Q Z : Cartesian (Matrix ι ι ℂ)}
variable {P : Matrix ι ι ℂ}

lemma nested_tensor (h : Invariant (ntrL α) T) (i j k : Fin 3)
    (U V X : Matrix ι ι ℂ) :
    trL ⁅T i ⊗ₖ U,⁅T j ⊗ₖ V,T k ⊗ₖ X⁆⁆ =
      orientation (I*variance (ntrL α) T/2) i j k • ⁅U,V*X⁆ -
      orientation (I*variance (ntrL α) T/2) i k j • ⁅U,X*V⁆ := by
  rw [Ring.lie_def (T j ⊗ₖ V),← mul_kronecker_mul,← mul_kronecker_mul,lie_sub,trL_sub,
    trace_bracket,trace_bracket,h.third,h.third]

lemma paired (x y : Matrix ι ι ℂ) :
    ⁅x,y*x⁆ + ⁅x,x*y⁆ = -⁅y,x*x⁆ := by
  simp only [Ring.lie_def]
  noncomm_ring

lemma along_x (h : Invariant (ntrL α) T) (Q : Cartesian (Matrix ι ι ℂ)) :
    trL ⁅spinBond T Q,⁅spinBond T Q,T 0 ⊗ₖ Q 1⁆⁆ =
      -((I*variance (ntrL α) T/2) • ⁅Q 2,Q 1*Q 1⁆) -
        (I*variance (ntrL α) T/2) • ⁅Q 2,Q 1*Q 1⁆ -
        (I*variance (ntrL α) T/2) • ⁅Q 2,Q 1*Q 1⁆ := by
  have he := congrArg (fun y => (I*variance (ntrL α) T/2) • y) (paired (Q 1) (Q 2))
  simp only [smul_add,smul_neg] at he
  simp only [spinBond,Fin.sum_univ_three,add_lie,lie_add,trL_add,nested_tensor h,
    orientation,zero_smul,neg_smul,sub_zero,zero_add,add_zero,
    sub_neg_eq_add]
  rw [he]
  abel

lemma along_y (h : Invariant (ntrL α) T) (Q : Cartesian (Matrix ι ι ℂ)) :
    trL ⁅spinBond T Q,⁅spinBond T Q,T 1 ⊗ₖ Q 0⁆⁆ =
      ((I*variance (ntrL α) T/2) • ⁅Q 2,Q 0*Q 0⁆) +
        (I*variance (ntrL α) T/2) • ⁅Q 2,Q 0*Q 0⁆ +
        (I*variance (ntrL α) T/2) • ⁅Q 2,Q 0*Q 0⁆ := by
  have he := congrArg (fun y => (I*variance (ntrL α) T/2) • y) (paired (Q 0) (Q 2))
  simp only [smul_add,smul_neg] at he
  simp only [spinBond,Fin.sum_univ_three,add_lie,lie_add,trL_add,nested_tensor h,
    orientation,zero_smul,neg_smul,sub_zero,zero_add,add_zero,sub_neg_eq_add]
  rw [show ∀ x y : Matrix ι ι ℂ, -x-y = -(x+y) from fun _ _ => by abel,he]
  abel

theorem third_zero (h : Invariant (ntrL α) T) (hq : Cartesian.Vector Q Q) :
    trL ⁅spinBond T Q,⁅spinBond T Q,⁅spinBond T Q,axis T ι⁆⁆⁆ = 0 := by
  have he : ⁅Q 2,Q 1*Q 1⁆ = -⁅Q 2,Q 0*Q 0⁆ := by
    rw [leibniz,leibniz,hq.zx,hq.zy,neg_mul,mul_neg]
    simp only [smul_mul_assoc,mul_smul_comm]
    abel
  rw [first_ad h.spin,comm_smul,comm_smul,lie_sub,lie_sub,trL_smul,trL_sub,
    along_x h,along_y h,he,smul_neg]
  simp [sub_neg_eq_add]

end Kpz.ThermalTransport.FiniteRow.SpinMoment
