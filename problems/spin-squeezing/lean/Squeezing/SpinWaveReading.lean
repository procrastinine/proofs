module

public import Squeezing.SpinWaveSolution

@[expose] public section

/-!
# The fluctuation in a uniform reading after subtracting the conserved spin
-/

noncomputable section
namespace Squeezing.SpinWave
open Filter Real RotationSpectrum
open scoped Topology
open WaveLocalization WaveLocalization.Pair
open scoped InnerProductSpace
variable {ι ι' : Type} [Fintype ι] [Fintype ι']
variable {C L : Operator ι} {K γ m q t : ℝ}

namespace Modes

variable (D : Modes ι' C L K)

variable {e : Vectors ι}

def residual (e : Vectors ι) (t : ℝ) := mulBy (fun i => sinc (t*D.ω i)) (D.tilt e)

theorem residual_norm (e : Vectors ι) (t : ℝ) :
    ‖D.residual e t‖^2 = remaining (D.tilt e) D.ω t := norm_sinc _ _ _

theorem residual_bound (he : ‖e‖ = 1) (t : ℝ) : ‖D.residual e t‖ ≤ K :=
  (mulBy_bound _ (fun _ => abs_sinc_le_one _) _).trans (D.tilt_bound he)

theorem residual_orthogonal (he : ‖e‖ = 1) (hl : L e = 0) (t : ℝ) :
    ⟪D.residual e t,D.b e⟫_ℝ = 0 := by
  rw [residual,mulBy_symm,D.constant hl (fun w => sinc (t*w)) (by simp),D.orthogonal he]

theorem first_component (he : ‖e‖ = 1) (hl : L e = 0) (t : ℝ) :
    ⟪D.first (D.a e) t,e⟫_ℝ = 1 := by
  conv_lhs => rhs; rw [←D.S_b e]
  rw [first,D.dual,mulBy_symm,D.constant hl (fun w => cos (t*w)) (by simp),D.ab he]

theorem first_bounds (he : ‖e‖ = 1) (hl : L e = 0) (t : ℝ) :
    1 ≤ ‖D.first (D.a e) t‖ ∧ ‖D.first (D.a e) t‖ ≤ K^2 := by
  constructor
  · simpa only [D.first_component he hl,he,mul_one] using
      real_inner_le_norm (D.first (D.a e) t) e
  · rw [sq]
    apply (D.upperT _).trans
    exact mul_le_mul_of_nonneg_left ((mulBy_bound _ (fun _ => abs_cos_le_one _) _).trans
      (D.a_bound he)) D.positive.le

theorem second_component (hl : L e = 0) (t : ℝ) :
    D.second (D.a e) t =
      D.S (t • D.residual e t + (D.speed e*t) • D.b e) := by
  have hh : mulBy (fun i => t*sinc (t*D.ω i)) (D.a e) =
      t • mulBy (fun i => sinc (t*D.ω i)) (D.a e) := by
    apply PiLp.ext
    intro i
    exact mul_assoc _ _ _
  rw [second,hh,D.decompose e,map_add,(mulBy _).map_smul,
      D.constant hl (fun w => sinc (t*w)) (by simp),smul_add,smul_smul,mul_comm t]
  rfl

end Modes

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The real norm squared on the two spin components is their
symmetrized input covariance in units of the independent spin noise. -/
structure Input (ι : Type) [Fintype ι] (F : Type*)
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] where
  Y : Vectors ι →ₗᵢ[ℝ] F
  Z : Vectors ι →ₗᵢ[ℝ] F
  cross : ∀ u v, ⟪Y u, Z v⟫_ℝ = 0

namespace Input
variable (I : Input ι F)

def field (x : Vectors (ι ⊕ ι)) := I.Y (y x) + I.Z (z x)

def linear (C L : Operator ι) (e : Vectors ι) (t : ℝ) :=
  I.field (ContinuousLinearMap.adjoint (wave (generator C L) t) (join e 0))

end Input

namespace Modes
variable (D : Modes ι' C L K) (I : Input ι F)

def compose := I.Z.toLinearMap.comp D.S.toLinearEquiv.toLinearMap

@[simp] theorem compose_apply (v : Vectors ι') : D.compose I v = I.Z (D.S v) := rfl

theorem plane {e : Vectors ι} {r : F} (he : ‖e‖ = 1) (hl : L e = 0)
    (t : ℝ) (hr : ‖r‖ ≤ 1/2) :
    Plane (D.compose I) (D.b e) (D.residual e t) (I.Y (D.first (D.a e) t)) r (K^2) where
  large := one_le_pow₀ D.large
  signal := by rw [LinearIsometry.norm_map]; exact (D.first_bounds he hl t).1
  bounded := by rw [LinearIsometry.norm_map]; exact (D.first_bounds he hl t).2
  small := hr
  lower x := by
    rw [compose_apply,LinearIsometry.norm_map]
    exact (D.lowerS _).trans (mul_le_mul_of_nonneg_right
      (le_self_pow₀ D.large (by decide)) (norm_nonneg _))
  upper x := by
    rw [compose_apply,LinearIsometry.norm_map]
    exact (D.upperS _).trans (mul_le_mul_of_nonneg_right
      (le_self_pow₀ D.large (by decide)) (norm_nonneg _))
  normalized := by rw [compose_apply,S_b,LinearIsometry.norm_map,he]
  axial := D.residual_orthogonal he hl t
  transverse x := I.cross _ _

theorem form {e : Vectors ι} (hl : L e = 0) (t : ℝ) (Y : F) :
    reading (D.compose I) (D.b e) (D.residual e t) (I.Y (D.first (D.a e) t))
      (Y - I.linear C L e t) (D.speed e) t = Y := by
  rw [reading,Input.linear,Input.field,D.coefficients,y_join,z_join,
      D.second_component hl,compose_apply,add_sub_cancel]

end Modes
end Squeezing.SpinWave
