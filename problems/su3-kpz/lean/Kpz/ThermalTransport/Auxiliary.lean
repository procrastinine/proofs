import Kpz.ThermalTransport.Weighted
import Kpz.Rows.RowK

/-!
# The tracial register attached to a finite Gibbs state

The embedding into the physical tensor factor respects Gibbs weights,
and normalized partial trace over the auxiliary space is a contraction
in operator norm.
-/

noncomputable section
open Matrix Kpz.Lax Kpz.Rows Kpz.CurrentBound Kpz.ThermalState
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.Auxiliary

variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable (α) (H : Matrix ι ι ℂ)

/-- Embedding as a star homomorphism. -/
def physical (ι : Type) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℂ →⋆ₐ[ℂ] Matrix (α × ι) (α × ι) ℂ :=
  { siteHom α ι with map_star' := fun X => (conjTranspose_siteHom X).symm }

theorem norm_siteHom : ‖siteHom α ι H‖ ≤ ‖H‖ :=
  NonUnitalStarAlgHom.norm_apply_le (physical α ι) H

theorem weight_siteHom (β : ℝ) : weight (siteHom α ι H) β = siteHom α ι (weight H β) := by
  have hc : Continuous (siteHom α ι) := (siteHom α ι).toLinearMap.continuous_of_finiteDimensional
  have he := NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (siteHom α ι) hc
    (β • -H) ((NormedSpace.expSeries_radius_eq_top ℂ (Matrix ι ι ℂ)).symm ▸ edist_lt_top _ _)
  rw [← Complex.coe_smul,map_smul,map_neg,Complex.coe_smul] at he
  exact he.symm

variable {α}

def put (ι : Type) [Fintype ι] [DecidableEq ι] (a : α) : Matrix (α × ι) ι ℂ :=
  Matrix.of fun p j => if p.1 = a then (1 : Matrix ι ι ℂ) p.2 j else 0

theorem put_isometry (a : α) : (put ι a)ᴴ * put ι a = 1 := by
  ext i j
  simp [put,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,eq_comm]

variable (M : Matrix (α × ι) (α × ι) ℂ)

theorem put_corner (a : α) (i j : ι) :
    ((put ι a)ᴴ * M * put ι a) i j = M (a,i) (a,j) := by
  simp [put,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,eq_comm,apply_ite]

theorem ptrA_corner :
    ptrA M = (Fintype.card α : ℂ)⁻¹ • ∑ a, (put ι a)ᴴ * M * put ι a := by
  ext i j
  simp only [ptrA,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,put_corner]

theorem gibbs_joint (β : ℝ) :
    gibbs (siteHom α ι H) β M = gibbs H β (ptrA M) := by
  rw [gibbs,gibbs,partition,partition,weight_siteHom,Kpz.Rows.Finite.trace_mul_ptrA,
    siteHom_apply,trace_kronecker,trace_one]
  simp only [div_eq_mul_inv,mul_inv]
  ring

variable [Nonempty ι]

theorem put_norm (a : α) : ‖put ι a‖ = 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (put ι a)
  rw [put_isometry,norm_one] at h
  nlinarith [norm_nonneg (put ι a)]

theorem norm_ptrA [Nonempty α] : ‖ptrA M‖ ≤ ‖M‖ := by
  have hb (a : α) : ‖(put ι a)ᴴ * M * put ι a‖ ≤ ‖M‖ := by
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [put_norm,mul_one]
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose,put_norm,one_mul]
  rw [ptrA_corner,norm_smul,norm_inv,Complex.norm_natCast]
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    _ ≤ (Fintype.card α : ℝ)⁻¹ * ∑ _a : α, ‖M‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun a _ => hb a) (by positivity)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ hc]

end Kpz.ThermalTransport.Auxiliary
