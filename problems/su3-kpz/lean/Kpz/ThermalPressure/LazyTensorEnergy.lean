import Kpz.ThermalPressure.LazyTensor

/-!
# The tracial energy of the conjugation defect
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open scoped InnerProductSpace

namespace HalfLine
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

variable {η : Bond d} {β : ℝ} {G : GibbsLimit η β} {R : Gate α d} {T : Train η R}

open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Gap Finset
open Kpz.Profile.Scatter.Recovery Kpz.Profile.Casimir Kpz.Profile.Cut Kpz.Rows.Gate

variable {S Z X : Tensor α d} {ρ L : ℝ}

def defectMap (R : Gate α d) : Mat α →ₗ[ℂ] PairM α (Fin d) where
  toFun := defect R
  map_add' X Y := by simp only [defect,map_add,Matrix.add_mul,Matrix.mul_add]; abel
  map_smul' z X := by rw [defect,defect,map_smul,Matrix.mul_smul,Matrix.smul_mul,smul_sub]; rfl

omit [NeZero d] [Nonempty α] in
lemma defect_star (R : Gate α d) (X : Mat α) :
    (defectMap R X)ᴴ = defectMap R Xᴴ := by
  change (defect R X)ᴴ = defect R Xᴴ
  rw [defect,defect,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_conjTranspose,conjTranspose_auxHom,Matrix.mul_assoc]

lemma defect_action (h : Brackets S (gateTensor R)) (i j : Fin d) (X : Mat α) :
    adM (totalAction S i j) (defectMap R X) = defectMap R (adM (S i j) X) := by
  have h₁ := total_commute h i j
  rw [gateTensor, AlgEquiv.apply_symm_apply] at h₁
  have h₂ := unitary_commute_adjoint h₁ R.unit_left
  have h₃ : adM (totalAction S i j) R.R = 0 := sub_eq_zero.mpr h₁.eq
  have h₄ : adM (totalAction S i j) R.Rᴴ = 0 := sub_eq_zero.mpr h₂.eq
  change adM _ (defect R X) = defect R _
  rw [defect,defect,map_sub,ad_leibniz,ad_leibniz,h₃,h₄,
    Matrix.zero_mul,zero_add,Matrix.mul_zero,add_zero,total_aux]

lemma defect_energy (R : Gate α d) (X : Tensor α d) :
    energy (gateTensor R) X = mass (onTensor (defectMap R) X) := by
  have he (q : Index d) :
      (∑ p, hn (deriv (gateTensor R) X p q)^2) = hn (defectMap R (Gap.block X q))^2 := by
    have hw (Y : Mat α) : defectMap R Y = -(R.Rᴴ * adM R.R (auxHom α (Fin d) Y)) := by
      change defect R Y = _
      rw [defect,ad_apply,Matrix.mul_sub,← Matrix.mul_assoc,R.unit_left,Matrix.one_mul,neg_sub,
        ← Matrix.mul_assoc]
    rw [hw,hn_neg,hn_mul_unitary_left R.unit_right,Fintype.sum_prod_type]
    simp only [Gap.deriv,Gap.block,comm_block]
    exact (flatten_energy (flatten.symm (adM R.R (auxHom α (Fin d) (Gap.block X q))))).symm.trans
      (by rw [AlgEquiv.apply_symm_apply])
  rw [Gap.energy,sum_comm]
  simp only [he,Fintype.sum_prod_type,Gap.block,Gap.mass,onTensor,Matrix.of_apply]

end HalfLine

end Kpz.ThermalPressure

