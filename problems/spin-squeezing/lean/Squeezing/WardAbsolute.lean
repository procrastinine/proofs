module

public import Squeezing.WardPrepared

@[expose] public section

/-!
# The absolute value of a finite spin operator

An absolute value S of A is positive and obeys S² = A* A. The polar
factor is constructed on its support and set to zero on its kernel.
The estimates apply also to rank-deficient operators such as a spin ladder.
-/

noncomputable section
namespace Squeezing.Ward
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Velocity
open scoped InnerProductSpace

variable {N : ℕ} {A S T : Op N}

structure Absolute (A S : Op N) : Prop where
  positive : 0 ≤ S
  square : S*S = star A*A

theorem positive_basis (h : 0 ≤ S) :
    ∃ (b : OrthonormalBasis (Fin (2^N)) ℂ (Space N)) (p : Fin (2^N) → ℝ),
      (∀ i, S (b i) = (p i:ℂ) • b i) ∧ ∀ i, 0 ≤ p i := by
  have hp := ContinuousLinearMap.nonneg_iff_isPositive.mp h
  obtain ⟨b,p,he⟩ := eigenbasis _ hp.isSymmetric
  refine ⟨b,p,he,fun i => ?_⟩
  rw [←level_expval S (b i) (p i) (b.norm_eq_one i) (he i)]
  exact hp.re_inner_nonneg_right _

theorem hs_shift (h : 0 ≤ S) : hs T ≤ hs (T * (S+1)) := by
  obtain ⟨b,p,he,hp⟩ := positive_basis h
  apply (sq_le_sq₀ hs_nonneg hs_nonneg).mp
  rw [hs_basis b,hs_basis b]
  refine Finset.sum_le_sum fun i _ => ?_
  have hh : (S+1) (b i) = ((p i + 1:ℝ):ℂ) • b i := by
    rw [add_apply,one_apply_eq_self,he,Complex.ofReal_add,Complex.ofReal_one,add_smul,one_smul]
  rw [mul_apply_eq_comp,hh,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (hp i) zero_le_one)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_left (hp i))) 2

namespace Absolute

theorem exists_absolute (A : Op N) : ∃ S, Absolute A S := by
  have hp : 0 ≤ star A*A := by
    apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
    refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (by
      change star (star A*A) = _
      rw [star_mul,star_star]),fun v => ?_⟩
    change 0 ≤ (inner ℂ (star A (A v)) v).re
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,norm_square]
    positivity
  obtain ⟨b,p,he,hp⟩ := positive_basis hp
  let q := fun i => Real.sqrt (p i)
  let S := spectral b q
  refine ⟨S,?_,?_⟩
  · apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
    refine ⟨fun v w => (spectral_move b q v w).symm,fun v => ?_⟩
    change 0 ≤ (inner ℂ (S v) v).re
    rw [←spectral_move b q v v]
    change 0 ≤ expval S v
    rw [diagonal_form S b q (spectral_level b q)]
    unfold q
    positivity
  apply on_basis b
  intro i
  unfold S q
  rw [mul_apply_eq_comp,spectral_level,map_smul,spectral_level,smul_smul,←sq,
    ←Complex.ofReal_pow,Real.sq_sqrt (hp i),he]

theorem symmetric (h : Absolute A S) : S.toLinearMap.IsSymmetric :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp h.positive).isSymmetric

theorem star_eq (h : Absolute A S) : star S = S :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr h.symmetric

theorem action (h : Absolute A S) (v : Space N) : ‖S v‖ = ‖A v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have he : inner ℂ (S v) (S v) = inner ℂ v (S (S v)) := h.symmetric _ _
  rw [←norm_square,he,←mul_apply_eq_comp,h.square,mul_apply_eq_comp,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,norm_square]

theorem norm_le (h : Absolute A S) : ‖S‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw [h.action]
  exact A.le_opNorm v

theorem polar (h : Absolute A S) : ∃ V : Op N, ‖V‖ ≤ 1 ∧ V*S = A := by
  obtain ⟨b,p,he,hp⟩ := positive_basis h.positive
  let P := spectral b (fun i => (p i)⁻¹)
  have hsp : S*P = spectral b (fun i => p i*(p i)⁻¹) := by
    apply on_basis b
    intro i
    unfold P
    rw [mul_apply_eq_comp,spectral_level,map_smul,he,smul_smul,spectral_level,
      Complex.ofReal_mul,mul_comm]
  have hn : ‖S*P‖ ≤ 1 := by
    rw [hsp]
    apply spectral_norm b zero_le_one
    intro i
    by_cases hz : p i = 0
    · simp [hz]
    simp [hz]
  refine ⟨A*P,?_,?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [mul_apply_eq_comp,←h.action,←mul_apply_eq_comp]
    exact ((S*P).le_opNorm v).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  apply on_basis b
  intro i
  rw [mul_apply_eq_comp,he]
  by_cases hz : p i = 0
  · have hv := h.action (b i)
    rw [he,hz,Complex.ofReal_zero,zero_smul,norm_zero] at hv
    rw [hz,Complex.ofReal_zero,zero_smul,map_zero,norm_eq_zero.mp hv.symm]
  unfold P
  rw [mul_apply_eq_comp,map_smul,spectral_level,smul_smul,
    ←Complex.ofReal_mul,mul_inv_cancel₀ hz,Complex.ofReal_one,one_smul]

end Absolute
end Squeezing.Ward
