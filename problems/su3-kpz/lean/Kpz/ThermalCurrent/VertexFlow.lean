import Kpz.ThermalCurrent.VertexTurn

/-!
# Exponential evolution under a skew-adjoint generator

For a nonunitary generator the interpolation still has a bounded
commutator with every observable. Only the commutator with the
generator and the elapsed time are needed.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalTransport
open Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator
namespace Kpz.ThermalCurrent.Turn

variable {τ : Type} [Fintype τ] [DecidableEq τ]
    {R X Y : Matrix τ τ ℂ}

variable {Z : Matrix τ τ ℂ}

def flow (Z : Matrix τ τ ℂ) (t : ℝ) := NormedSpace.exp (t • Z)

theorem flow_zero (Z : Matrix τ τ ℂ) : flow Z 0 = 1 := by simp [flow]
theorem flow_one (Z : Matrix τ τ ℂ) : flow Z 1 = NormedSpace.exp Z := by simp [flow]

theorem flow_add (Z : Matrix τ τ ℂ) (s t : ℝ) :
    flow Z (s+t) = flow Z s * flow Z t := by
  unfold flow
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left s).smul_right t)

theorem flow_star (hz : Zᴴ = -Z) (t : ℝ) : (flow Z t)ᴴ = flow Z (-t) := by
  rw [flow,← Matrix.exp_conjTranspose,conjTranspose_smul,hz,star_trivial,
    flow,smul_neg,neg_smul]

theorem flow_unitary (hz : Zᴴ = -Z) (t : ℝ) : (flow Z t)ᴴ * flow Z t = 1 := by
  rw [flow_star hz,← flow_add,neg_add_cancel,flow_zero]

theorem flow_unitary' (hz : Zᴴ = -Z) (t : ℝ) : flow Z t * (flow Z t)ᴴ = 1 := by
  rw [flow_star hz,← flow_add,add_neg_cancel,flow_zero]

theorem flow_derivative (Z : Matrix τ τ ℂ) (t : ℝ) :
    HasDerivAt (flow Z) (flow Z t * Z) t :=
  hasDerivAt_exp_smul_const Z t

theorem flow_derivative' (Z : Matrix τ τ ℂ) (t : ℝ) :
    HasDerivAt (flow Z) (Z * flow Z t) t :=
  hasDerivAt_exp_smul_const' Z t

theorem flow_derivative_star (hz : Zᴴ = -Z) (t : ℝ) :
    HasDerivAt (fun u => (flow Z u)ᴴ) (-(Z * (flow Z t)ᴴ)) t := by
  refine (flow_derivative Z t).star.congr_deriv ?_
  change (flow Z t * Z)ᴴ = _
  rw [conjTranspose_mul,hz,Matrix.neg_mul]

theorem flow_derivative_star' (hz : Zᴴ = -Z) (t : ℝ) :
    HasDerivAt (fun u => (flow Z u)ᴴ) (-((flow Z t)ᴴ * Z)) t := by
  refine (flow_derivative' Z t).star.congr_deriv ?_
  change (Z * flow Z t)ᴴ = _
  rw [conjTranspose_mul,hz,Matrix.mul_neg]

theorem flow_ad_derivative (hz : Zᴴ = -Z) (Y : Matrix τ τ ℂ) (t : ℝ) :
    HasDerivAt (fun u => (flow Z u)ᴴ * Y * flow Z u)
      ((flow Z t)ᴴ * adM Y Z * flow Z t) t := by
  refine (((flow_derivative_star' hz t).mul_const Y).mul
    (flow_derivative' Z t)).congr_deriv ?_
  simp only [ad_apply,Matrix.neg_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
  abel

variable [Nonempty τ]

theorem flow_comm (hz : Zᴴ = -Z) (Y : Matrix τ τ ℂ) (t : ℝ) :
    ‖adM Y (flow Z t)‖ ≤ |t| * ‖adM Y Z‖ := by
  let f := fun u => (flow Z u)ᴴ * Y * flow Z u
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (s := Set.univ)
    (fun u _ => (flow_ad_derivative hz Y u).hasDerivWithinAt)
    (fun u _ => sandwich_norm (flow_unitary hz u) (adM Y Z))
    convex_univ (Set.mem_univ 0) (Set.mem_univ t)
  simp only [f,flow_zero,conjTranspose_one,Matrix.one_mul,Matrix.mul_one,sub_zero,
    Real.norm_eq_abs] at hm
  have he : adM Y (flow Z t) = flow Z t * ((flow Z t)ᴴ * Y * flow Z t - Y) := by
    rw [Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,flow_unitary' hz,
      Matrix.one_mul,ad_apply]
  rw [he,mul_comm |t|]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_unitary (flow_unitary hz t),one_mul]
  exact hm

end Kpz.ThermalCurrent.Turn
