import Kpz.Ballistic.PassVariance
import Kpz.ThermalTransport.Interior

/-!
# Variances on a subinterval with a register

After tracing out a free register, the second moment of a joint
observable becomes the expectation of a positive physical matrix.
Applying the comparison for an interval to its square root gives the
same estimate before tracing out the register.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d m n : ℕ} [NeZero d]
open scoped MatrixOrder ComplexOrder
variable (η : Bond d) (β : ℝ)

lemma deviation_pad_joint {o : ℕ} (h : o+(m+1) ≤ n+1) (A : Joint α d (m+1)) :
    deviation (free η α n) β (pad (n+1) o A) ≤
      correctionBound η (β/2)^4 * deviation (free η α m) β A := by
  refine deviation_map β (free_herm η) (free_herm η) (pad (n+1) o) pad_one (fun M => ?_) A
  let X := ptrA (Mᴴ*M)
  have hp : 0 ≤ X := ptr_positive (star_mul_self_nonneg M)
  let Y := CFC.sqrt X
  have hh : Yᴴ * Y = X := by
    change star Y * Y = X
    rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg X)).star_eq]
    exact CFC.sqrt_mul_sqrt_self X hp
  have he := freeNorm_pad η β h Y
  rw [freeNorm,freeNorm,← Experiment.pad_adjoint,← padL_mul h,hh] at he
  rw [free,free,← pad_star,← pad_mul _ _ h,gibbs_joint,gibbs_joint,ptrA_pad]
  exact he

lemma deviation_free {ι : Type} [Fintype ι] [DecidableEq ι] (H A : Matrix ι ι ℂ) :
    deviation (siteHom α _ H) β (siteHom α _ A) = deviation H β A := by
  simp only [deviation,covariance,connected,conjTranspose_siteHom,← map_mul,
    gibbs_joint,Gate.ptrA_siteHomG]

lemma deviation_perturbed_rev {i : Fin (n+1)} {X : Joint α d (n+1)} {B : ℝ}
    (h : Perturbation i X B) (A : Joint α d (n+1)) :
    deviation (free η α n) β A ≤ Real.sqrt (comparison η β B) * deviation (free η α n + X) β A := by
  refine deviation_map β (h.hermitian η) (free_herm η) LinearMap.id rfl (fun M => ?_) A
  rw [← Real.sqrt_mul (comparison_nonneg η β B)]
  apply Real.sqrt_le_sqrt
  refine (Auxiliary.second_moment _ _ β M (h.hermitian η) (free_herm η)).trans ?_
  have hp := gibbs_nonneg _ M β (h.hermitian η)
  unfold comparison
  gcongr
  · exact h.relative_inv _ _
  · exact h.relative_norm _ _

end Kpz.Ballistic
