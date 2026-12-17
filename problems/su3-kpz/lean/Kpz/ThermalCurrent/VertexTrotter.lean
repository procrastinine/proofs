import Kpz.ThermalCurrent.VertexFlow

/-!
# Product approximation for skew-adjoint generators

An interpolation between the two exponential evolutions has a
derivative controlled by one commutator. This gives a comparison
in operator norm, independent of the dimension.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalTransport
open Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator
namespace Kpz.ThermalCurrent.Turn

variable {τ : Type} [Fintype τ] [DecidableEq τ]
    {R X Y : Matrix τ τ ℂ}

variable {Z W : Matrix τ τ ℂ}

theorem flow_reverse (Z : Matrix τ τ ℂ) (t : ℝ) :
    HasDerivAt (fun u => flow Z (1-u)) (-(flow Z (1-t)*Z)) t := by
  have h := (flow_derivative Z (1-t)).scomp t ((hasDerivAt_id' t).const_sub 1)
  simpa only [Function.comp_def,neg_one_smul] using h

private theorem trotter_identity {B : Type} [Ring B] (U V X Z W : B) :
    (-(U*(Z+W))*V + U*(Z*V))*X + (U*V)*(W*X) = U*(V*W-W*V)*X := by
  noncomm_ring

theorem trotter_derivative (Z W : Matrix τ τ ℂ) (t : ℝ) :
    HasDerivAt (fun u => flow (Z+W) (1-u) * flow Z u * flow W u)
      (flow (Z+W) (1-t) * adM (flow Z t) W * flow W t) t := by
  refine (((flow_reverse (Z+W) t).mul (flow_derivative' Z t)).mul
    (flow_derivative' W t)).congr_deriv ?_
  exact trotter_identity (flow (Z+W) (1-t)) (flow Z t) (flow W t) Z W

omit [Fintype τ] [DecidableEq τ] in
theorem skew_add (hz : Zᴴ = -Z) (hw : Wᴴ = -W) : (Z+W)ᴴ = -(Z+W) := by
  rw [conjTranspose_add,hz,hw,neg_add]

variable [Nonempty τ]

theorem norm_flow (hz : Zᴴ = -Z) (t : ℝ) : ‖flow Z t‖ = 1 :=
  norm_unitary (flow_unitary hz t)

theorem trotter_bound (hz : Zᴴ = -Z) (hw : Wᴴ = -W) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖flow (Z+W) (1-t) * adM (flow Z t) W * flow W t‖ ≤ ‖adM Z W‖ := by
  refine (norm_mul_le _ _).trans ?_
  rw [norm_flow hw,mul_one]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_flow (skew_add hz hw),one_mul,ad_skew,norm_neg]
  refine (flow_comm hz W t).trans ?_
  rw [ad_skew W Z,norm_neg,abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

theorem flow_add_bound (hz : Zᴴ = -Z) (hw : Wᴴ = -W) :
    ‖flow (Z+W) 1 - flow Z 1 * flow W 1‖ ≤ ‖adM Z W‖ := by
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.Icc (0:ℝ) 1)
    (fun t _ => (trotter_derivative Z W t).hasDerivWithinAt)
    (fun _ ht => trotter_bound hz hw ht)
    (convex_Icc _ _) (Set.right_mem_Icc.mpr zero_le_one) (Set.left_mem_Icc.mpr zero_le_one)
  simpa only [sub_self,sub_zero,flow_zero,Matrix.one_mul,Matrix.mul_one,zero_sub,norm_neg,
    norm_one,mul_one] using hm

end Kpz.ThermalCurrent.Turn
