import Kpz.YangianCorrected.RegisterProjection

/-!
# Compression to the conventional register-first coordinates
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalState.Fusion Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected.Symmetric

open Fundamental
variable {α : Type} [Fintype α] [DecidableEq α]
variable {s : ℕ} {q j : Triple (Mat α)} {M : ℕ → Block (Mat α)}


def inclusion (α : Type) [DecidableEq α] (s : ℕ) :
    Matrix (α × Cfg 2 s) (SymIdx 2 s × α) ℂ :=
  Matrix.of fun x y => if x.1 = y.2 then symJ 2 s x.2 y.1 else 0

theorem inclusion_isometry :
    (inclusion α s)ᴴ * inclusion α s = 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  have he := congrArg (fun M => M i j) (symJ_conj_mul (d:=2) (s:=s))
  by_cases h : a = b
  · subst b
    simpa [inclusion,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul]
      using he
  · simp only [inclusion,Matrix.mul_apply,Fintype.sum_prod_type,conjTranspose_apply,of_apply,
      apply_ite star,star_zero,ite_mul,mul_ite,zero_mul,mul_zero,Matrix.one_apply]
    rw [ite_eq_right (by simp [h])]
    apply Finset.sum_eq_zero
    intro c _
    by_cases hc : c = a <;> simp [hc,h]

theorem inclusion_range : inclusion α s * (inclusion α s)ᴴ = projection α s := by
  ext ⟨a,x⟩ ⟨b,y⟩
  rw [projection,siteHom_apply,kronecker_apply]
  by_cases h : a = b
  · subst b
    simp [inclusion,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul]
  · simp [inclusion,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,h,Ne.symm h]

def reduce (α : Type) [Fintype α] [DecidableEq α] (s : ℕ) :
    PairM α (Cfg 2 s) →ₗ[ℂ] PairM (SymIdx 2 s) α where
  toFun X := (inclusion α s)ᴴ * X * inclusion α s
  map_add' X Y := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul,Matrix.smul_mul];rfl

lemma reduce_star (X : PairM α (Cfg 2 s)) : reduce α s (star X) = star (reduce α s X) := by
  change (inclusion α s)ᴴ * Xᴴ * inclusion α s =
    ((inclusion α s)ᴴ * X * inclusion α s)ᴴ
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem corner (α : Type) [Fintype α] [DecidableEq α] (s : ℕ) :
    Corner (reduce α s) (projection α s) where
  one := by
    change (inclusion α s)ᴴ * 1 * inclusion α s = 1
    rw [Matrix.mul_one,inclusion_isometry]
  left X := by
    change (inclusion α s)ᴴ * (projection α s * X) * inclusion α s = _
    rw [← inclusion_range,← Matrix.mul_assoc,← Matrix.mul_assoc,inclusion_isometry,Matrix.one_mul]
    rfl
  right X := by
    change (inclusion α s)ᴴ * (X * projection α s) * inclusion α s = _
    rw [← inclusion_range,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,
      inclusion_isometry,Matrix.mul_one,← Matrix.mul_assoc]
    rfl
  middle X Y := by
    simp only [reduce,LinearMap.coe_mk,AddHom.coe_mk,← inclusion_range,Matrix.mul_assoc]

def contraction (α : Type) [Fintype α] [DecidableEq α] (s : ℕ) :=
  (reduce α s).toContinuousLinearMap

theorem inclusion_le : ‖inclusion α s‖ ≤ 1 := by
  have h : ‖inclusion α s‖ * ‖inclusion α s‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self,inclusion_isometry]
    have he := Matrix.l2_opNorm_conjTranspose_mul_self
      (1:PairM (SymIdx 2 s) α)
    rw [conjTranspose_one,Matrix.one_mul] at he
    nlinarith
  nlinarith

theorem contraction_le : ‖contraction α s‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X => ?_
  rw [one_mul]
  change ‖(inclusion α s)ᴴ * X * inclusion α s‖ ≤ _
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  have ht := (Matrix.l2_opNorm_conjTranspose (inclusion α s)).trans_le inclusion_le
  exact (mul_le_of_le_one_right (norm_nonneg _) inclusion_le).trans
    ((Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ht))

end Kpz.Yangian.Corrected.Symmetric
