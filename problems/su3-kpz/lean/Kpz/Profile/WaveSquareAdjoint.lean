module

public import Kpz.Profile.WaveSquareColumns

/-!
# Adjoint on the Hilbert–Schmidt space

Parseval's identity applied in the two orders interchanges the row
and column energies. Consequently taking the adjoint acts isometrically
on the real Hilbert space of square-summable columns.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal lp

namespace Kpz.Profile.UniformColour.Certificate.Square.Circle

open Schur

lemma parseval (x : Space) : HasSum (fun i => ‖⟪basis i,x⟫_ℂ‖^2) (‖x‖^2) := by
  have h := lp.hasSum_norm (p:=2) (by simp) (basis.repr x)
  simpa only [HilbertBasis.repr_apply_apply,LinearIsometryEquiv.norm_map,
    ENNReal.toReal_ofNat,Real.rpow_ofNat] using h

lemma square_summable {X : ℤ → Space} (h : Summable (fun i => ‖X i‖^2)) :
    Memℓp X 2 := by
  apply memℓp_gen
  simpa using h

namespace Columns

variable (X Y : Columns)

lemma adjoint_energy :
    HasSum (fun j => ‖star (op X) (basis j)‖^2) (‖X‖^2) := by
  let f : ℤ → ℤ → ℝ := fun i j => ‖⟪basis j,X i⟫_ℂ‖^2
  have hs : Summable (Function.uncurry f) := by
    apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
    exact ⟨fun i => (parseval (X i)).summable,
      (sum_norm X).summable.congr fun i => (parseval (X i)).tsum_eq.symm⟩
  have ht (j : ℤ) : ∑' i, f i j = ‖star (op X) (basis j)‖^2 := by
    rw [← (parseval _).tsum_eq]
    apply tsum_congr
    intro i
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,op_basis,
      norm_inner_symm]
  have hh := ((summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp hs.prod_symm).2
  have he : (∑' j, ∑' i, f i j) = ‖X‖^2 := by
    rw [hs.tsum_comm,← (sum_norm X).tsum_eq]
    exact tsum_congr fun i => (parseval (X i)).tsum_eq
  have hg : HasSum (fun j => ∑' i, f i j) (‖X‖^2) := he ▸ hh.hasSum
  simpa only [ht] using hg

def adjoint : Columns :=
  ⟨fun i => star (op X) (basis i),square_summable (adjoint_energy X).summable⟩

lemma op_adjoint : op (adjoint X) = star (op X) := by
  apply ext_basis
  exact op_basis _

lemma adjoint_norm : ‖adjoint X‖ = ‖X‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  exact (sum_norm (adjoint X)).unique (adjoint_energy X)

lemma adjoint_adjoint : adjoint (adjoint X) = X := by
  apply faithful
  rw [op_adjoint,op_adjoint,star_star]

lemma op_add : op (X+Y) = op X + op Y := map_add inclusion X Y

lemma adjoint_add : adjoint (X+Y) = adjoint X + adjoint Y := by
  apply faithful
  rw [op_adjoint,op_add,star_add,op_add,op_adjoint,op_adjoint]

lemma adjoint_inner : ⟪adjoint X,adjoint Y⟫_ℝ = ⟪X,Y⟫_ℝ := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← adjoint_add,adjoint_norm,adjoint_norm,adjoint_norm]

end Columns

end Kpz.Profile.UniformColour.Certificate.Square.Circle
