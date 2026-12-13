module

public import Squeezing.WeakAxisEvolution
public import Squeezing.WeakAxisSplit

@[expose] public section

/-!
# Initial expectations in the two pieces of the polarized input

The generator has zero mean on the input. The imaginary shift makes
its mixed energy between the two pieces purely imaginary, so the
energies cancel. The same shift determines initial derivatives of
self-adjoint observables.
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} [NeZero N] {b : ℕ} {g a h : ℝ} {v w : Space N}


theorem energy_plus (hn : 1 < N) (g : ℝ) : expval (generator N g) (plusX N) = 0 := by
  have ht : (1:Fin N).val = 1 := Nat.mod_eq_of_lt hn
  have hz : (1:Fin N) ≠ 0 := Fin.ne_of_val_ne (by rw [ht,Fin.val_zero];decide)
  have hi (i : Fin N) : i ≠ i+1 := fun he =>
    hz (add_left_cancel (show i+1=i+0 from he.symm.trans (add_zero _).symm))
  have he (i : Fin N) : Trace.amplitude (plusX N) i (i+1) = 0 := by
    rw [Trace.amplitude,←Radius.ket_up,HybridProduct.ket_inner,
      ite_eq_right (Ne.symm (GraphSpin.Quench.double_ne (hi i)))]
  rw [expval,←inner_conj_symm,Complex.conj_re,Trace.source]
  simp [he]

theorem budget_parts (hn : 1 < N) {φ : Space N}
    (hφ : -I • (generator N g φ) = (h:ℂ) • (φ-plusX N)) :
    expval (generator N g) φ = -expval (generator N g) (plusX N-φ) := by
  have hm : (⟪plusX N-φ,generator N g φ⟫_ℂ).re = 0 := by
    rw [Resolvent.value hφ,inner_smul_right,inner_self_eq_norm_sq_to_K]
    change (-(h:ℂ)*I*(‖plusX N-φ‖:ℂ)^2).re = 0
    rw [←Complex.ofReal_pow]
    simp only [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.I_re,
      Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  have hr : (⟪φ,generator N g (plusX N)⟫_ℂ).re = (⟪plusX N,generator N g φ⟫_ℂ).re := by
    rw [Radius.move (generator_star N g),←inner_conj_symm,Complex.conj_re]
  rw [inner_sub_left,Complex.sub_re] at hm
  have he := energy_plus hn g
  rw [expval] at he
  rw [expval,expval,map_sub,inner_sub_right,inner_sub_left,inner_sub_left,
    Complex.sub_re,Complex.sub_re,Complex.sub_re]
  linarith only [he,hm,hr]

theorem torque_parts (L : Op N) (hL : star L = L) {φ : Space N}
    (hφ : -I • (generator N g φ) = (h:ℂ) • (φ-plusX N)) :
    expval (torque (generator N g) L) φ =
      2*h*(expval L φ - (⟪L (plusX N),φ⟫_ℂ).re) := by
  have he : ⟪φ,torque (generator N g) L φ⟫_ℂ =
      ⟪-I • (generator N g φ),L φ⟫_ℂ + ⟪L φ,-I • (generator N g φ)⟫_ℂ := by
    change ⟪φ,I • (generator N g (L φ) - L (generator N g φ))⟫_ℂ = _
    rw [inner_smul_right,inner_sub_right,Radius.move (generator_star N g),
      Radius.move hL φ (generator N g φ),inner_smul_left,inner_smul_right,map_neg,Complex.conj_I]
    ring
  rw [expval,he,hφ,←inner_conj_symm (L φ) ((h:ℂ) • (φ-plusX N)),
    Complex.add_re,Complex.conj_re,inner_smul_left,Complex.conj_ofReal,
    Complex.re_ofReal_mul,inner_sub_left,Complex.sub_re,Radius.move hL (plusX N),expval]
  ring

omit [NeZero N] in
theorem count_plus (N : ℕ) : count N (plusX N) = plusX N := by
  rw [count,Radius.M,add_apply,smul_apply,one_apply_eq_self,Radius.number_eq,
    sub_apply,smul_apply,one_apply_eq_self,jx_plusX]
  push_cast
  module

omit [NeZero N] in
theorem count_parts (φ : Space N) :
    expval (count N) (plusX N-φ) =
      ‖plusX N-φ‖^2 + expval (count N) φ - ‖φ‖^2 := by
  have hn : Radius.number N (plusX N) = 0 := by
    rw [Radius.number_eq,sub_apply,smul_apply,one_apply_eq_self,jx_plusX]
    push_cast
    module
  rw [count_eval,count_eval,expval,expval,map_sub,hn,zero_sub,inner_sub_left,inner_neg_right,
    inner_neg_right,Radius.move (Radius.number_star N) (plusX N),hn,inner_zero_left]
  simp only [Complex.sub_re,Complex.neg_re,Complex.zero_re]
  ring

end Squeezing.WeakAxis
