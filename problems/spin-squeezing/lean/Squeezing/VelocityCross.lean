module

public import Squeezing.VelocitySecant

@[expose] public section

/-!
# Crossed products with a spin at a different time

The left and right factors may be taken at two different times in the
observation interval. Replace each by the same spin at the instantaneous
velocity time. Only this equal-time commutator needs a support bound.
-/

noncomputable section
namespace Squeezing.Velocity
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum

variable {N k : ℕ} {H A B : Op N} {β C K R s t x y u : ℝ}

def localRate (k : ℕ) (K C : ℝ) := 4*k*K*C
def bracketRate (k : ℕ) (K C : ℝ) := 2*(2*k:ℕ)*C*localRate k K C

theorem motion_norm (h : H.toLinearMap.IsSymmetric)
    (b : Average B k C (R^2)) (x y : ℝ) :
    ‖translate H B x-translate H B y‖ ≤ 2*C := by
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add ((translate_norm h).trans (Expansion.norm b))
    ((translate_norm h).trans (Expansion.norm b)))

theorem motion_work (h : H.toLinearMap.IsSymmetric) (e : Expansion H k K (K*N))
    (b : Average B k C (R^2)) (x y : ℝ) :
    work H (translate H B x-translate H B y) β ≤ 2*C + 2*localRate k K C := by
  have he : comm H (translate H B x-translate H B y) =
      translate H (comm H B) x-translate H (comm H B) y := by
    rw [←comm_translate h,←comm_translate h]
    change H*(_-_)-(_-_)*H = H*_ - _*H-(H*_ - _*H)
    rw [mul_sub,sub_mul,sub_sub_sub_comm]
  rw [work,he]
  exact add_le_add (motion_norm h b _ _)
    ((thermal_le_norm h).trans (motion_norm h (b.deriv e) _ _))

theorem equal_time (h : H.toLinearMap.IsSymmetric) (e : Expansion H k K (K*N))
    (a : Average A k C (R^2)) (b : Average B k C (R^2)) (hr : 0 < R) :
    thermal H (comm (translate H B s) (velocity H ((R:ℂ) • A) s)) β ≤ bracketRate k K C / R := by
  have he : comm B (Complex.I • comm H ((R:ℂ) • A)) =
      Complex.I • ((R:ℂ) • comm B (comm H A)) := by
    have hv (X Y : Op N) (z : ℂ) : comm X (z • Y) = z • comm X Y := by
      change X*(z • Y)-(z • Y)*X = z • (X*Y-Y*X)
      rw [mul_scalar,scalar_mul,scalar_sub]
    rw [hv,hv,hv]
  rw [velocity,←translate_comm h,translate_thermal h,he,thermal_smul h,thermal_smul h,
    Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  refine (mul_le_mul_of_nonneg_left
    ((thermal_le_norm h).trans (b.small (a.deriv e))) hr.le).trans_eq ?_
  change R * (bracketRate k K C / R^2) = _
  field_simp

theorem part_motion (h : H.toLinearMap.IsSymmetric) (e : Expansion H k K (K*N))
    (b : Average B k C (R^2)) (b' : Average (star B) k C (R^2))
    (hr : 0 < R) (hβ : 0 < β) (ht : 0 < t)
    (hx : x ∈ Set.uIcc 0 t) (hy : y ∈ Set.uIcc 0 t) :
    thermal H (translate H B x-translate H B y) β ≤ speedCost k K (2*C) β * (t/R) := by
  have hg := interval_gap hx hy
  rw [sub_zero,abs_of_pos ht] at hg
  have hp := (complex_speed h e b b' hr hβ 0).positive
  rw [←mul_div_assoc]
  exact (motion h e b b' hr hβ y x).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hg hp) hr.le)

def crossCost (k : ℕ) (K C β u t R : ℝ) :=
  let S := speedCost k K (2*C) β
  let D := localRate k K C
  S * (3*Real.exp (β*u)*u*(S*(t/R)) + 2*C/u) + bracketRate k K C / R +
    S * (u*(S*(t/R)) + (2*C+2*D)/u)

theorem instantaneous_cross (h : H.toLinearMap.IsSymmetric) (e : Expansion H k K (K*N))
    (a : Average A k C (R^2)) (a' : Average (star A) k C (R^2))
    (b : Average B k C (R^2)) (b' : Average (star B) k C (R^2))
    (hr : 0 < R) (hβ : 0 < β) (ht : 0 < t) (hu : 0 < u)
    (hx : x ∈ Set.uIcc 0 t) (hy : y ∈ Set.uIcc 0 t) (hs : s ∈ Set.uIcc 0 t) :
    let D := velocity H ((R:ℂ) • A) s
    thermal H (translate H B x*D - D*translate H B y) β ≤ crossCost k K C β u t R := by
  intro D
  have hv := complex_speed h e a a' hr hβ s
  have he : translate H B x * D - D * translate H B y =
      (translate H B x-translate H B s)*D + comm (translate H B s) D +
        D*(translate H B s-translate H B y) := by
    have hh : comm (translate H B s) D = translate H B s * D - D * translate H B s := rfl
    rw [hh,sub_mul,mul_sub]
    abel
  rw [he]
  refine (thermal_add h).trans (add_le_add ((thermal_add h).trans (add_le_add
    ((hv.right _ hu).trans ?_) (equal_time h e a b hr))) ((hv.left.bound _ hu).trans ?_))
  · exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (part_motion h e b b' hr hβ ht hx hs) (by positivity))
      (div_le_div_of_nonneg_right (motion_norm h b _ _) hu.le)) hv.positive
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (part_motion h e b b' hr hβ ht hs hy) hu.le)
    (div_le_div_of_nonneg_right (motion_work h e b _ _) hu.le)) hv.positive

theorem crossed (h : H.toLinearMap.IsSymmetric) (e : Expansion H k K (K*N))
    (a : Average A k C (R^2)) (a' : Average (star A) k C (R^2))
    (b : Average B k C (R^2)) (b' : Average (star B) k C (R^2))
    (hr : 0 < R) (hβ : 0 < β) (ht : 0 < t) (hu : 0 < u)
    (hx : x ∈ Set.uIcc 0 t) (hy : y ∈ Set.uIcc 0 t) :
    thermal H (translate H B x * jump H A R t - jump H A R t * translate H B y) β ≤
      crossCost k K C β u t R := by
  rw [jump,mul_scalar,scalar_mul,←scalar_sub,thermal_smul h,norm_neg,Complex.norm_I,one_mul]
  exact secant_path (A:=(R:ℂ) • A) h ht (left (translate H B x)-right (translate H B y))
    (fun _ hs => instantaneous_cross h e a a' b b' hr hβ ht hu hx hy hs)

end Squeezing.Velocity
