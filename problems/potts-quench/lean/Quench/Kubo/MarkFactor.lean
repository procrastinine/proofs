module

public import Quench.Kubo.MovingMark

/-!
# Diagonal source and probe matrices as trace Hölder factors
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Matrix NormedSpace Protocol
open scoped Matrix.Norms.Operator Classical

variable {I : Type*} [Fintype I] [DecidableEq I]
  {X Y D W : Matrix I I ℂ} {A B M F r s : ℝ} {z w : ℂ}

local notation "V" => EuclideanSpace ℂ I

theorem diagonal_factor {d : I → ℂ} (hF : 0 < F) (h : ∀ i, ‖d i‖ ≤ F) :
    TraceBound (toEuclideanLin (Matrix.diagonal d)) 0 F := by
  let e : I ≃ EigenIndex V := Fintype.equivFinOfCardEq (by simp)
  let P : PowerFactor V := {
    basis := (EuclideanSpace.basisFun I ℂ).reindex e
    weight := fun _ => ((Fintype.card (EigenIndex V):ℝ)+1)⁻¹
    unit := fun j => d (e.symm j) / F
    nonnegative := fun _ => by positivity
    mass := by
      rw [sum_const,card_univ,nsmul_eq_mul,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
      linarith
    bound := fun j => by
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hF.le,div_le_iff₀ hF,one_mul]
      exact h _ }
  have hp : toEuclideanLin (Matrix.diagonal d) = (F:ℂ) • P.op 0 := by
    apply P.basis.toBasis.ext
    intro j
    change toEuclideanLin (Matrix.diagonal d) (P.basis j) = (F:ℂ) • P.op 0 (P.basis j)
    rw [PowerFactor.op,spectralMap_basis,smul_smul]
    have hu : (F:ℂ) * P.coeff 0 j = d (e.symm j) := by
      have hm : (0:ℝ) < ((Fintype.card (EigenIndex V):ℝ)+1)⁻¹ := by positivity
      simp only [PowerFactor.coeff,P,hm.ne',ite_false,mul_zero,Complex.exp_zero,mul_one]
      exact mul_div_cancel₀ _ (by exact_mod_cast hF.ne')
    rw [hu]
    simp only [P,OrthonormalBasis.reindex_apply,EuclideanSpace.basisFun_apply]
    apply WithLp.ofLp_injective 2
    change Matrix.diagonal d *ᵥ Pi.single (e.symm j) 1 =
      d (e.symm j) • Pi.single (e.symm j) (1:ℂ)
    rw [Matrix.diagonal_mulVec_single]
    ext k
    by_cases he : k = e.symm j <;> simp [he]
  have hh := (TraceBound.factor P (z := 0) (by simp)).smul (F:ℂ)
  rw [← hp,Complex.zero_re,Complex.norm_real,Real.norm_of_nonneg hF.le,mul_one] at hh
  exact hh

theorem real_factor {d : I → ℝ} (hF : 0 < F) (h : ∀ i, |d i| ≤ F) :
    TraceBound (toEuclideanLin (embed I (Matrix.diagonal d))) 0 F := by
  have he : embed I (Matrix.diagonal d) = Matrix.diagonal (fun i => (d i:ℂ)) := by
    ext i j
    by_cases h : i = j <;> simp [embed_apply,h]
  rw [he]
  exact diagonal_factor hF (by simpa)

theorem diagonal_hermitian (d : I → ℝ) :
    (embed I (Matrix.diagonal d)).IsHermitian := by
  rw [IsHermitian]
  ext i j
  by_cases h : i = j <;> simp [embed_apply,h,Ne.symm]

theorem zero_factor_smul (hd : TraceBound (toEuclideanLin D) 0 F) (r : ℝ) :
    TraceBound (toEuclideanLin (r • D)) 0 (|r| * F) := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ),map_smul]
  simpa using hd.smul (r:ℂ)

theorem zero_factor_neg (hd : TraceBound (toEuclideanLin D) 0 F) :
    TraceBound (toEuclideanLin (-D)) 0 F := by
  simpa using zero_factor_smul hd (-1)

end Quench.Potts.Kubo
end
