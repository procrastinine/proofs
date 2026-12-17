import Kpz.ThermalCurrent.VertexFlow

/-!
# A projected exponential flow

The variation of the projection is bounded using the commutator
with the generator. For a traced spin state, the simultaneous
rotation of all physical spins will drop out of this expression.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalTransport
open Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator
namespace Kpz.ThermalCurrent.Turn

variable {τ : Type} [Fintype τ] [DecidableEq τ]
    {R X Y : Matrix τ τ ℂ}

variable {Z : Matrix τ τ ℂ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem flow_frame_derivative (hz : Zᴴ = -Z) (X : Matrix τ τ ℂ) (t : ℝ) :
    HasDerivAt (fun u => (flow Z u)ᴴ * X * flow Z u)
      (adM ((flow Z t)ᴴ * X * flow Z t) Z) t := by
  refine (((flow_derivative_star hz t).mul_const X).mul
    (flow_derivative Z t)).congr_deriv ?_
  simp only [ad_apply,Matrix.neg_mul,Matrix.mul_assoc]
  abel

theorem flow_variation {K : ℝ} (hz : Zᴴ = -Z) (L : Matrix τ τ ℂ →ₗ[ℝ] E)
    (hl : ∀ X, ‖L X‖ ≤ ‖X‖)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖L (adM ((flow Z t)ᴴ * X * flow Z t) Z)‖ ≤ K) :
    ‖L ((flow Z 1)ᴴ * X * flow Z 1) - L X‖ ≤ K := by
  let L' := L.mkContinuous 1 (fun D => by simpa using hl D)
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.Icc (0:ℝ) 1)
    (fun u _ => (L'.hasFDerivAt.comp_hasDerivAt u
      (flow_frame_derivative hz X u)).hasDerivWithinAt)
    h (convex_Icc _ _) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa only [L',Function.comp_apply,LinearMap.mkContinuous_apply,flow_zero,
    conjTranspose_one,Matrix.one_mul,Matrix.mul_one,sub_zero,norm_one,mul_one] using hm

variable [Nonempty τ]

theorem flow_acted_comm (hz : Zᴴ = -Z) (hc : Commute X Y) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖adM Y ((flow Z t)ᴴ * X * flow Z t)‖ ≤ 2 * ‖X‖ * ‖adM Y Z‖ := by
  have h (u : ℝ) (hu : |u| ≤ 1) : ‖adM Y (flow Z u)‖ ≤ ‖adM Y Z‖ :=
    (flow_comm hz Y u).trans (mul_le_of_le_one_left (norm_nonneg _) hu)
  have hv : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
  rw [flow_star hz,ad_mul,ad_mul,ad_eq_zero hc.symm.eq,Matrix.mul_zero,add_zero]
  refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans ?_)
  rw [norm_unitary (flow_unitary hz t),mul_one]
  refine (add_le_add (norm_mul_le ..)
    (mul_le_mul_of_nonneg_right (norm_mul_le ..) (norm_nonneg _))).trans ?_
  rw [norm_unitary (flow_unitary hz (-t)),one_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_right (h (-t) (by rwa [abs_neg])) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (h t hv) (norm_nonneg _))).trans_eq (by ring)

end Kpz.ThermalCurrent.Turn
