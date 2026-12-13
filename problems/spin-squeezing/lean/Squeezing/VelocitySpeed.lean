module

public import Squeezing.VelocityPath

@[expose] public section

/-!
# Bounds for velocities of complex observables

Separating the Hermitian and skew-Hermitian parts allows the Gaussian
estimates to be used for the charged spin. The following inequalities
are stable under linear combinations and time averages.
-/

noncomputable section
namespace Squeezing.Velocity
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum

variable {N k : ℕ} {H A B : Op N} {β C K L R t : ℝ}

structure Speed (H A : Op N) (β C : ℝ) : Prop where
  size : thermal H A β ≤ C
  left : Multiplier H A β C
  right : ∀ (U : Op N) {u : ℝ}, 0 < u →
    thermal H (U*A) β ≤ C * (3*Real.exp (β*u)*u*thermal H U β + ‖U‖/u)

namespace Speed

theorem positive (v : Speed H A β C) : 0 ≤ C := v.left.positive

theorem add (v : Speed H A β C) (w : Speed H B β L)
    (h : H.toLinearMap.IsSymmetric) : Speed H (A+B) β (C+L) := by
  refine ⟨(thermal_add h).trans (add_le_add v.size w.size),
    ⟨add_nonneg v.positive w.positive,fun U u hu => ?_⟩,fun U u hu => ?_⟩
  · rw [add_mul,add_mul]
    exact (thermal_add h).trans (add_le_add (v.left.bound _ hu) (w.left.bound _ hu))
  rw [mul_add,add_mul]
  exact (thermal_add h).trans (add_le_add (v.right _ hu) (w.right _ hu))

theorem smul (v : Speed H A β C) (h : H.toLinearMap.IsSymmetric) (z : ℂ) :
    Speed H (z • A) β (‖z‖*C) := by
  refine ⟨?_,v.left.smul h z,fun U u hu => ?_⟩
  · rw [thermal_smul h]
    exact mul_le_mul_of_nonneg_left v.size (norm_nonneg _)
  rw [mul_scalar,thermal_smul h,mul_assoc]
  exact mul_le_mul_of_nonneg_left (v.right _ hu) (norm_nonneg _)

theorem grow (v : Speed H A β C) (hc : C ≤ L) : Speed H A β L := by
  refine ⟨v.size.trans hc,v.left.grow hc,fun U u hu => (v.right _ hu).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hc
    (add_nonneg (mul_nonneg (by positivity) thermal_nonneg) (by positivity))

end Speed

def velocity (H A : Op N) (t : ℝ) := translate H (Complex.I • comm H A) t

theorem velocity_add (H A B : Op N) (t : ℝ) :
    velocity H (A+B) t = velocity H A t + velocity H B t := by
  have he : comm H (A+B) = comm H A + comm H B := by
    change H*(A+B)-(A+B)*H = (H*A-A*H)+(H*B-B*H)
    rw [mul_add,add_mul,add_sub_add_comm]
  have hc : Complex.I • (comm H A + comm H B) =
      Complex.I • comm H A + Complex.I • comm H B := smul_add _ _ _
  rw [velocity,he,hc,velocity,velocity,translate,mul_add,add_mul,translate,translate]

theorem velocity_smul (H A : Op N) (t : ℝ) (z : ℂ) :
    velocity H (z • A) t = z • velocity H A t := by
  have he : comm H (z • A) = z • comm H A := by
    change H*(z • A)-(z • A)*H = z • (H*A-A*H)
    rw [mul_scalar,scalar_mul,scalar_sub]
  rw [velocity,he,smul_comm Complex.I z,translate_smul,velocity]

def rms (L : ℝ) := Real.sqrt (4 * Real.exp L)
def speedCost (k : ℕ) (K C β : ℝ) :=
  1 + 4 * projectionCost β (derivativeCost k K C β 0) +
    rms (derivativeCost k K C β 0) + rms (derivativeCost k K C β 1)

theorem hermitian_speed (h : H.toLinearMap.IsSymmetric) (s : A.toLinearMap.IsSymmetric)
    (e : Expansion H k K (K*N)) (a : Fluctuation A k C R)
    (hr : 0 < R) (hβ : 0 < β) (t : ℝ) :
    Speed H (velocity H A t) β (speedCost k K C β) := by
  have he : velocity H A t = iteratedDeriv (0+1) (translate H A) t := by
    rw [iterated h,derivative,derivative,velocity]
  let c := projectionCost β (derivativeCost k K C β 0)
  let p := rms (derivativeCost k K C β 0)
  let q := rms (derivativeCost k K C β 1)
  have hc : 0 ≤ c := projectionCost_nonneg hβ (derivativeCost_pos e a hr hβ 0)
  have hp : 0 ≤ p := Real.sqrt_nonneg _
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hC : 1 + 4*c + p + q = speedCost k K C β := rfl
  rw [he,←hC]
  refine ⟨(iterated_thermal h s e a hr hβ 0 t).trans (show p ≤ _ by linarith),
    (iterated_multiplier h s e a hr hβ 0 t).grow (show 1 + 4*c ≤ _ by linarith),
    fun U u hu => ?_⟩
  have hu' := thermal_nonneg (H:=H) (A:=U) (β:=β)
  refine (right_product h (iterated_symmetric h s _ t) (iterated_gaussian h s e a hr hβ 0 t)
    hβ (derivativeCost_pos e a hr hβ 0) hu hu).trans ?_
  rw [mul_add (1+4*c+p+q)]
  refine add_le_add (le_mul_of_one_le_left (by positivity) (by linarith)) ?_
  have hd := iterated_energy h s e a hr hβ 1 t
  rw [←add_div,←mul_div_assoc,←mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hu.le
  rw [mul_comm ‖U‖]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact (add_le_add_right hd _).trans (show 4*c + q ≤ _ by linarith)

theorem parts (A : Op N) :
    A = ((2:ℂ)⁻¹) • ((A+star A) + Complex.I • (-Complex.I • (A-star A))) := by
  rw [Spin.scalar_mul,mul_neg,Complex.I_mul_I,neg_neg,one_smul,
    show A+star A+(A-star A)=A+A by abel,←two_smul ℂ,Spin.scalar_mul,
    inv_mul_cancel₀ (by norm_num),one_smul]

theorem parts_local (a : Average A k C (R^2)) (b : Average (star A) k C (R^2))
    (hr : 0 < R) :
    Average (A+star A) k (2*C) (R^2) ∧
    Average (-Complex.I • (A-star A)) k (2*C) (R^2) := by
  have hb := b.smul (-1:ℂ)
  rw [Spin.scalar_neg,one_smul,norm_neg,norm_one,one_mul] at hb
  have ht := (a.add hb).smul (-Complex.I)
  rw [norm_neg,Complex.norm_I,one_mul,←sub_eq_add_neg] at ht
  exact ⟨(a.add b).larger le_rfl (by linarith) (sq_pos_of_pos hr),
    ht.larger le_rfl (by linarith) (sq_pos_of_pos hr)⟩

theorem parts_symmetric (A : Op N) :
    (A+star A).toLinearMap.IsSymmetric ∧ (-Complex.I • (A-star A)).toLinearMap.IsSymmetric := by
  constructor
  · apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    change star (A+star A) = _
    rw [Radius.star_plus,star_star,add_comm]
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
  change star (-Complex.I • (A-star A)) = _
  rw [Radius.star_const,Radius.star_minus,star_star,Complex.star_def,map_neg,Complex.conj_I,
    neg_neg,Spin.scalar_neg,←neg_sub A,smul_neg]

theorem complex_speed (h : H.toLinearMap.IsSymmetric)
    (e : Expansion H k K (K*N))
    (a : Average A k C (R^2)) (b : Average (star A) k C (R^2))
    (hr : 0 < R) (hβ : 0 < β) (t : ℝ) :
    Speed H (velocity H ((R:ℂ) • A) t) β (speedCost k K (2*C) β) := by
  have hh {B : Op N} (s : B.toLinearMap.IsSymmetric) (f : Average B k (2*C) (R^2)) :
      Speed H (velocity H ((R:ℂ) • B) t) β (speedCost k K (2*C) β) :=
    hermitian_speed h (LinearMap.IsSymmetric.smul (Complex.conj_ofReal R) s) e
      (f.scaled hr) hr hβ t
  obtain ⟨hx,hy⟩ := parts_local a b hr
  obtain ⟨sx,sy⟩ := parts_symmetric A
  have hw := ((hh sx hx).add ((hh sy hy).smul h Complex.I) h).smul h ((2:ℂ)⁻¹)
  rw [norm_inv,show ‖(2:ℂ)‖ = 2 by norm_num,Complex.norm_I,one_mul,
    show ∀ x : ℝ, 2⁻¹*(x+x)=x by intro x;ring] at hw
  rw [parts A,smul_comm (R:ℂ) ((2:ℂ)⁻¹),smul_add,smul_comm (R:ℂ) Complex.I,
    velocity_smul,velocity_add,velocity_smul _ _ _ Complex.I]
  exact hw

end Squeezing.Velocity
