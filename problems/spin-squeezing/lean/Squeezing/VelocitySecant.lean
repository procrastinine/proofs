module

public import Squeezing.VelocitySpeed
public import Squeezing.WardCharged

@[expose] public section

/-!
# Finite differences of the spin

The scaled difference of a spatial average has the same two multiplication
bounds as its instantaneous velocity. The mean value argument also applies
after any time-independent linear map, including distinct left and right
multipliers in a commutator estimate.
-/

noncomputable section
namespace Squeezing.Velocity
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum

variable {N k : ℕ} {H Q A B : Op N} {β C K R s t : ℝ}

def secant (H A : Op N) (t : ℝ) := (t:ℂ)⁻¹ • (translate H A t-A)

def jump (H A : Op N) (R t : ℝ) := -Complex.I • secant H ((R:ℂ) • A) t

theorem secant_path (h : H.toLinearMap.IsSymmetric) (ht : 0 < t)
    (T : Op N →L[ℂ] Op N)
    (hv : ∀ x ∈ Set.uIcc 0 t, thermal H (T (velocity H A x)) β ≤ C) :
    thermal H (T (secant H A t)) β ≤ C := by
  have hd (x) : HasDerivAt (fun y => T (translate H A y)) (T (velocity H A x)) x :=
    (T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x (derivative_at h A x)
  have hh := thermal_path h hd hv
  rw [translate_zero,sub_zero,abs_of_pos ht] at hh
  rw [secant,map_smul,map_sub,thermal_smul h,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos ht,inv_mul_le_iff₀ ht]
  exact hh.trans_eq (mul_comm _ _)

theorem secant_speed (h : H.toLinearMap.IsSymmetric) (ht : 0 < t)
    (v : ∀ x, Speed H (velocity H A x) β C) :
    Speed H (secant H A t) β C := by
  refine ⟨secant_path h ht (ContinuousLinearMap.id ℂ _) (fun x _ => (v x).size),
    ⟨(v 0).positive,fun U u hu => ?_⟩,fun U u hu => ?_⟩
  · exact secant_path (A:=A) h ht (right U) (fun x _ => (v x).left.bound U hu)
  exact secant_path (A:=A) h ht (left U) (fun x _ => (v x).right U hu)

theorem jump_formula (H A : Op N) (R t : ℝ) :
    jump H A R t = (-Complex.I*((R/t:ℝ):ℂ)) • (translate H A t-A) := by
  rw [jump,secant,translate_smul,←scalar_sub,Spin.scalar_mul,Spin.scalar_mul,
    Complex.ofReal_div,div_eq_mul_inv,mul_assoc,mul_comm (t:ℂ)⁻¹]

theorem jump_star (H A : Op N) (R t : ℝ) :
    star (jump H A R t) = -(jump H (star A) R t) := by
  rw [jump_formula,Radius.star_const,Radius.star_minus,←translate_star,jump_formula,
    Complex.star_def,map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal,neg_neg,
    neg_mul,Spin.scalar_neg,neg_neg]

theorem jump_norm (h : H.toLinearMap.IsSymmetric) (hr : 0 < R) (ht : 0 < t) :
    ‖jump H A R t‖ ≤ R/t * (2*‖A‖) := by
  rw [jump_formula,norm_smul,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (div_pos hr ht)]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by positivity)
  rw [two_mul]
  exact add_le_add_left (translate_norm h) _

theorem jump_speed (h : H.toLinearMap.IsSymmetric)
    (e : Expansion H k K (K*N))
    (a : Average A k C (R^2)) (b : Average (star A) k C (R^2))
    (hr : 0 < R) (hβ : 0 < β) (ht : 0 < t) :
    Speed H (jump H A R t) β (speedCost k K (2*C) β) := by
  have hv := (secant_speed h ht (complex_speed h e a b hr hβ)).smul h (-Complex.I)
  rw [norm_neg,Complex.norm_I,one_mul] at hv
  exact hv

theorem jump_charge (h : H.toLinearMap.IsSymmetric) (hc : Commute H Q)
    {r : ℝ} (ha : Charged Q A r) : Charged Q (jump H A R t) r := by
  rw [jump_formula]
  exact ((ha.translate h hc t).sub ha).smul _

theorem motion (h : H.toLinearMap.IsSymmetric)
    (e : Expansion H k K (K*N))
    (a : Average A k C (R^2)) (b : Average (star A) k C (R^2))
    (hr : 0 < R) (hβ : 0 < β) (s t : ℝ) :
    thermal H (translate H A t-translate H A s) β ≤ speedCost k K (2*C) β * |t-s| / R := by
  have ht := thermal_path h (derivative_at h ((R:ℂ) • A)) (s:=s) (t:=t)
    (fun x _ => (complex_speed h e a b hr hβ x).size)
  rw [translate_smul,translate_smul,←scalar_sub,thermal_smul h,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at ht
  exact (le_div_iff₀' hr).mpr ht

end Squeezing.Velocity
