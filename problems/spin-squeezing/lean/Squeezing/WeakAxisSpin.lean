module

public import Squeezing.WeakAxisAlgebra
public import Squeezing.GraphCostReflection
public import Squeezing.FieldGroundRotational

@[expose] public section

/-!
# Exact symmetries and the transverse spin norm on the periodic chain

The charge and the spin reflection are conserved on the full spin
space. The Casimir bound then controls both transverse components
using only the initial or evolved number of reversed spins.
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} [NeZero N] {b : ℕ} {g a h : ℝ} {v w : Space N}


theorem generator_charge (N : ℕ) [NeZero N] (g : ℝ) :
    Commute (generator N g) (jz N) := by
  have hz (i : Fin N) : Commute (site Z i) (jz N) := by
    rw [z_halfSpin,Radius.site_sum]
    exact Commute.sum_right _ _ _ fun j _ => parallel Z i j
  have ha : Commute (axial N) (jz N) :=
    Commute.sum_left _ _ _ fun i _ => (hz i).mul_left (hz (i+1))
  exact (invariant N).z.add_left (commute_scale ha.symm _).symm

theorem generator_reflection (N : ℕ) [NeZero N] (g : ℝ) (v : Space N) :
    Parity.allX N (generator N g v) = generator N g (Parity.allX N v) := by
  have hz : ∀ b c, Z (!b) (!c) = (-1:ℂ)*Z b c := by
    intro b c
    cases b <;> cases c <;> simp [Z,sign]
  rw [generator,add_apply,map_add,GraphCost.rotational_reflection (invariant N),
    smul_apply,map_smul,add_apply,smul_apply]
  simp only [axial,sum_apply,map_sum,mul_apply_eq_comp,GraphCost.site_reflection hz,map_smul,smul_smul,
    neg_mul_neg,one_mul,one_smul]

omit [NeZero N] in
theorem length_bound (v : Space N) :
    expval (casimir N) v ≤ (N:ℝ)*(N+2)/4 * ‖v‖^2 := by
  by_cases hv : v = 0
  · simp [hv,expval]
  obtain ⟨u,hu,he⟩ := normalize_vector hv
  have ht := mul_le_mul_of_nonneg_left (HybridCap.casimir_upper u hu) (sq_nonneg ‖v‖)
  conv_lhs => rw [he,eval_scaled]
  exact ht.trans_eq (mul_comm _ _)

omit [NeZero N] in
theorem linear_norm (v : Space N) :
    ‖jy N v‖^2 + ‖jz N v‖^2 ≤ (N:ℝ)*expval (count N) v := by
  have hc := length_bound v
  rw [FieldGround.casimir_form] at hc
  have hd := sq_nonneg ‖Radius.number N v‖
  rw [Radius.number_eq,sub_apply,smul_apply,one_apply_eq_self,norm_sub_sq (𝕜:=ℂ),
    norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,inner_smul_left,
    Complex.conj_ofReal,RCLike.re_to_complex,Complex.re_ofReal_mul] at hd
  rw [jy,count_eval,Radius.number_eq,eval_sub,expval_rsmul,eval_one,expval]
  linarith only [hc,hd,mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (sq_nonneg ‖v‖)]

end Squeezing.WeakAxis
