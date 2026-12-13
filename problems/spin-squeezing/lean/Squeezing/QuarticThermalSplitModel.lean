module

public import Squeezing.QuarticThermalModel
public import Squeezing.ChainProjection

@[expose] public section

/-!
# An axial curvature that depends on the total spin sector

One can remove the quadratic term only in the symmetric subspace of the
spin system. A spatially uniform product state belongs to this subspace,
whereas the Gibbs state can assign it exponentially little weight.
-/

noncomputable section
namespace Squeezing.QuarticThermal

open ChainOperators ChainProjection Exchange HybridCasimir HybridQuench Axial
open scoped InnerProductSpace

variable {N : ℕ} {Edge : Type*} [Fintype Edge]

/-- On the permutation invariant subspace the axial energy is quartic.
The orthogonal complement has the additional term $Q^2/N$. -/
def split (l r : Edge → Fin N) (J : Edge → ℝ) : Op N :=
  magnet l r J 0 * projector N + magnet l r J 1 * (1 - projector N)

theorem projector_commutes {A : Op N} (h : SpatiallyInvariant A) :
    Commute (projector N) A := by
  apply ContinuousLinearMap.ext
  intro v
  change projector N (A v) = A (projector N v)
  rw [projector_apply,projector_apply,RCLike.real_smul_eq_coe_smul (K:=ℂ),
    RCLike.real_smul_eq_coe_smul (K:=ℂ),map_smul,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  exact congrArg (fun f : Op N => f v) (h p).eq

theorem rotational_projector (N : ℕ) : Rotational (projector N) := by
  refine ⟨projector_hermitian,projector_commutes (jx_invariant N),
    projector_commutes (transverse_invariant N 1 0),?_⟩
  rw [←PathQuench.transverse_z]
  exact projector_commutes (transverse_invariant N 0 1)

theorem projector_spatial (N : ℕ) : SpatiallyInvariant (projector N) := by
  intro p
  apply ContinuousLinearMap.ext
  intro v
  exact (permute_projector p v).trans (projector_permute p v).symm

theorem projector_base (l r : Edge → Fin N) (J : Edge → ℝ) :
    Commute (projector N) (base l r J) := by
  have h := rotational_projector N
  have hc : Commute (projector N) (casimir N) :=
    ((h.x.pow_right 2).add_right (h.y.pow_right 2)).add_right (h.z.pow_right 2)
  exact (exchange_commutes l r J _ (projector_spatial N)).symm.add_right
    (commute_scalar hc.symm _).symm

theorem projector_magnet (l r : Edge → Fin N) (J : Edge → ℝ) (b : ℝ) :
    Commute (projector N) (magnet l r J b) :=
  (projector_base l r J).add_right (Rotational.commute_profile (rotational_projector N).z _)

theorem projector_sq (N : ℕ) : projector N * projector N = projector N :=
  ContinuousLinearMap.ext projector_idempotent

theorem split_projector (l r : Edge → Fin N) (J : Edge → ℝ) :
    split l r J * projector N = magnet l r J 0 * projector N := by
  rw [split,add_mul,mul_assoc,mul_assoc,sub_mul,one_mul,projector_sq,sub_self,
    mul_zero,add_zero]

theorem split_complement (l r : Edge → Fin N) (J : Edge → ℝ) :
    split l r J * (1 - projector N) = magnet l r J 1 * (1 - projector N) := by
  rw [mul_sub,mul_one,split_projector,split,add_sub_cancel_left]

theorem split_symmetric (l r : Edge → Fin N) (J : Edge → ℝ) :
    (split l r J).toLinearMap.IsSymmetric := by
  intro u v
  have h (b : ℝ) : ⟪magnet l r J b (projector N u),v⟫_ℂ =
      ⟪u,magnet l r J b (projector N v)⟫_ℂ := by
    have hs : ⟪magnet l r J b (projector N u),v⟫_ℂ =
        ⟪projector N u,magnet l r J b v⟫_ℂ := symmetric l r J b _ _
    rw [hs,projector_hermitian]
    exact congrArg (fun A : Op N => ⟪u,A v⟫_ℂ) (projector_magnet l r J b).eq
  have hs : ⟪magnet l r J 1 u,v⟫_ℂ = ⟪u,magnet l r J 1 v⟫_ℂ := symmetric l r J 1 _ _
  change ⟪magnet l r J 0 (projector N u)+magnet l r J 1 (u-projector N u),v⟫_ℂ =
    ⟪u,magnet l r J 0 (projector N v)+magnet l r J 1 (v-projector N v)⟫_ℂ
  rw [inner_add_left,inner_add_right,map_sub,map_sub,inner_sub_left,inner_sub_right,h,h,hs]

theorem split_conserved (l r : Edge → Fin N) (J : Edge → ℝ) :
    Commute (split l r J) (jz N) :=
  ((conserved l r J 0).mul_left (rotational_projector N).z).add_left
    ((conserved l r J 1).mul_left ((Commute.one_left _).sub_left (rotational_projector N).z))

end Squeezing.QuarticThermal
