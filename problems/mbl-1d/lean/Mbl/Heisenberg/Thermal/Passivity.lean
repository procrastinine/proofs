module

public import Mbl.Heisenberg.Thermal.Expectations

/-!
# A finite-dimensional Gibbs inequality

In the eigenbasis of the Hamiltonian, exponential tilting bounds a
transition and its energy difference by the weight of the reversed
transition. This gives a volume-independent way to estimate how rarely
a spin can point against a strong thermal field.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Thermal

open Matrix Finset NormedSpace Mbl.Memory
open scoped Matrix.Norms.L2Operator

variable {Λ : Finset ℤ} {G U : Op Λ} {E : Config Λ → ℝ}

lemma coords_gibbs (hU : U ∈ unitary (Op Λ)) (hE : coords U G = realDiag E) (β : ℝ) :
    coords U (exp ((-β) • G)) = realDiag (fun i => Real.exp (-β * E i)) := by
  let : NormedAlgebra ℚ (Op Λ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have h : SemiconjBy (star U) G (coords U G) := by
    rw [SemiconjBy,coords,Matrix.mul_assoc (star U * G) U,hU.2,mul_one]
  have e := (h.smul_right (-β)).exp_right
  rw [coords,e,mul_assoc,hU.1,mul_one,hE,realDiag,← diagonal_smul,Matrix.exp_diagonal,
    realDiag]
  congr 1
  funext i
  rw [Pi.coe_exp,Pi.smul_apply,Complex.real_smul,← Complex.exp_eq_exp_ℂ,
    Complex.ofReal_exp,Complex.ofReal_mul]

lemma weighted_trace (hU : U ∈ unitary (Op Λ)) (hE : coords U G = realDiag E)
    (β : ℝ) (X Y : Op Λ) :
    (trace (exp ((-β) • G) * (star X * Y))).re =
      ∑ i, ∑ j, Real.exp (-β * E i) *
        (star (coords U X j i) * coords U Y j i).re := by
  rw [← coords_trace hU,coords_mul hU,coords_gibbs hU hE,coords_mul hU,coords_star,
    realDiag,trace,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply,diagonal_mul,Matrix.mul_apply,Finset.mul_sum,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [star_eq_conjTranspose,conjTranspose_apply,Complex.mul_re,Complex.ofReal_im,
    Complex.ofReal_re,zero_mul,sub_zero]

private lemma exp_reverse (a b β : ℝ) :
    -β * (Real.exp (-β*a) * (b-a)) ≤ Real.exp (-β*b) := by
  have he := Real.add_one_le_exp (-β * (b-a))
  have ht := mul_le_mul_of_nonneg_left he (Real.exp_pos (-β*a)).le
  rw [← Real.exp_add,show -β*a + -β*(b-a) = -β*b by ring] at ht
  linarith [Real.exp_pos (-β*a)]

private lemma transition (a b β : ℝ) (z : ℂ) :
    -β * (Real.exp (-β*a) * (star z * (((b-a:ℝ):ℂ)*z)).re) ≤
      Real.exp (-β*b) * (star (star z) * star z).re := by
  rw [mul_left_comm (star z),mul_comm (star z) z,star_star,Complex.star_def,
    Complex.mul_conj,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (exp_reverse a b β) (Complex.normSq_nonneg z))

theorem passivity (hG : IsSelfAdjoint G) (β : ℝ) (X : Op Λ) :
    -β * (gibbs G β (star X * (G * X-X * G))).re ≤ (gibbs G β (X * star X)).re := by
  let U := hG.isHermitian.eigenvectorUnitary
  have hU := U.property
  have hE := coords_spectral hG.isHermitian
  rw [gibbs,gibbs,partition hG,Complex.div_ofReal_re,Complex.div_ofReal_re,
    ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have he := weighted_trace hU hE β (star X) (star X)
  rw [star_star,coords_star,Finset.sum_comm] at he
  rw [weighted_trace hU hE,he,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [coords_commutator_apply hU hE,star_eq_conjTranspose,conjTranspose_apply]
  exact transition _ _ _ _

theorem passivity_bound (hG : IsSelfAdjoint G) (β : ℝ) (X : Op Λ) :
    -β * (gibbs G β (star X * (G * X-X * G))).re ≤ ‖X‖^2 := by
  refine (passivity hG β X).trans ((Complex.re_le_norm _).trans
    ((gibbs_norm_le hG _ _).trans ((norm_mul_le _ _).trans_eq ?_)))
  rw [norm_star,sq]

end Mbl.Heisenberg.Thermal
