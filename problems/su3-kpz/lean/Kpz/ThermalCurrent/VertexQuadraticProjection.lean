import Kpz.ThermalCurrent.VertexQuadraticRapid
import Kpz.ThermalCurrent.VertexContract

/-!
# The singleton projection

Projecting a register commutator onto the register alone removes the
spin terms. Only the even polynomial contributes, and its derivative
is smaller than the full commutator at sufficiently large rapidity.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

namespace Quadratic

variable (P : Quadratic V α s h)


open Kpz.ThermalRegister Kpz.ThermalRegister.Casimir

variable {M : Fin N → Mat α}

open Kpz.Profile.Scatter.Gap

def center : Module.End ℂ (PairM α (Fin d)) :=
  (auxHom α (Fin d)).toLinearMap ∘ₗ trRL

def excursion (u : ℝ) : Mat α →ₗ[ℂ] PairM α (Fin d) :=
  vcj (P.gate u).R - (auxHom α (Fin d)).toLinearMap

lemma center_apply (Y : PairM α (Fin d)) : center Y = auxHom α _ (trR Y) := rfl

lemma center_skew (u : ℝ) (X : Mat α) :
    center (adM (P.skewPart u) (auxHom α _ X)) = 0 := by
  rw [P.skew_ad,center_apply]
  simp [coupling,trR_sum,trR_kron,V.ntr_T]

lemma center_kick (u : ℝ) (X : Mat α) :
    (r s h u:ℂ) • center (P.kick u X) = center (adM P.C (auxHom α _ X)) := by
  change (r s h u:ℂ) • center (adM (P.gate u).R (auxHom α _ X)) = _
  rw [← map_smul,← ad_smul_left,← P.normalized_L]
  have he : P.L u = (u:ℂ)^2 • 1 + P.C + Complex.I • P.skewPart u := by
    unfold L C skewPart
    module
  have hx : adM (P.L u) (auxHom α _ X) = adM P.C (auxHom α _ X) +
      Complex.I • adM (P.skewPart u) (auxHom α _ X) := by
    rw [he]
    simp only [ad_apply,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      one_mul,mul_one]
    module
  rw [hx,map_add,map_smul,P.center_skew,smul_zero,add_zero]

lemma excursion_eq (u : ℝ) (X : Mat α) :
    P.excursion u X = -((P.gate u).Rᴴ * P.kick u X) := by
  change (P.gate u).Rᴴ * (X ⊗ₖ 1) * (P.gate u).R - X ⊗ₖ 1 =
    -((P.gate u).Rᴴ * adM (P.gate u).R (X ⊗ₖ 1))
  rw [ad_apply,Matrix.mul_sub,← Matrix.mul_assoc,(P.gate u).unit_left,one_mul,
    neg_sub,Matrix.mul_assoc]

lemma excursion_norm (u : ℝ) (X : Mat α) :
    hn (P.excursion u X) = hn (P.kick u X) := by
  rw [P.excursion_eq,hn_neg,hn_mul_unitary_left (P.gate u).unit_right]

variable [NeZero d]

lemma center_aux (X : Mat α) : center (auxHom α (Fin d) X) = auxHom α _ X := by
  rw [center_apply,auxHom_apply X,trR_kron_one]
  rfl

lemma center_norm_sq [Nonempty α] (Y : PairM α (Fin d)) :
    hn Y^2 = hn (center Y)^2 + hn (Y - center Y)^2 := by
  have h1 : ip (center Y) Y = hn (center Y)^2 := by
    rw [← ip_self,center_apply,ip_aux,ip_aux,auxHom_apply (trR _),trR_kron_one]
  rw [← ip_self (Y-center Y),ip_sub,ip_sub',ip_sub',ip_comm Y (center Y),h1,
    ip_self,ip_self]
  ring

lemma center_norm [Nonempty α] (Y : PairM α (Fin d)) : hn (center Y) ≤ hn Y :=
  le_of_sq_le_sq (by rw [center_norm_sq Y]; exact le_add_of_nonneg_right (sq_nonneg _))
    (hn_nonneg _)

def residual (u : ℝ) : Mat α →ₗ[ℂ] PairM α (Fin d) :=
  vcj (P.gate u).R - center ∘ₗ vcj (P.gate u).R

lemma residual_eq (u : ℝ) (X : Mat α) :
    P.residual u X = P.excursion u X - center (P.excursion u X) := by
  change vcj (P.gate u).R X - center (vcj (P.gate u).R X) =
    vcj (P.gate u).R X - auxHom α _ X - center (vcj (P.gate u).R X - auxHom α _ X)
  rw [map_sub,center_aux,sub_sub_sub_cancel_right]

omit [NeZero d] in
lemma residual_channel (u : ℝ) (X : Mat α) :
    P.residual u X = vcj (P.gate u).R X -
      auxHom α _ (channel (P.gate u).R 1 X) := by
  change _ - auxHom α _ (trR _) = _ - auxHom α _
    (contract 1 (vcj (P.gate u).R X))
  rw [contract_eq,map_one,one_mul]

end Quadratic
end Kpz.ThermalCurrent
