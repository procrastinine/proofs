module

public import Squeezing.DiffuseScore

@[expose] public section

/-!
# The unchanging part of the noise of a polarized quench
-/

noncomputable section
namespace Squeezing.DiffuseSpin
open Filter ChainOperators Exchange Mixed
open scoped Topology InnerProductSpace

variable {N : ℕ} {p : ℝ}

open GraphEnergy SpinTraces HybridCasimir OAT TowerIdentity Velocity GuardHilbert Conjecture
open Ward hiding ad
variable {H A : Op N} {k : ℕ} {J R t : ℝ}
open MixedNoise GraphEnergy.Thermal
variable {B : Op N}
variable {n : ℕ → ℕ} {ρ : ∀ i, Op (n i)} {r s e : ℕ → ℝ}
open GraphDynamics GraphEnergy.MeanField
variable {P : ∀ i, Mat (n i)} {c Jz β : ℝ}
open Layer.Thermal
open Velocity.Pointer hiding slope
variable {u v x b : ℝ} {T : Mat N}
open HybridGibbs
open GibbsSymmetry HybridProduct ThermalQuench
open Complex (I)

theorem score_identity (p : ℝ)
    (h : A * jz N - jz N * A = I • B) :
    mean (state N p 0) B =
      p * (mean (state N p 0) (A*jy N) + mean (state N p 0) (jy N*A)) := by
  let σ := state N p 0
  have he : I * basisTrace (σ*B) = (p:ℂ)*I *
      (basisTrace (σ*(A*jy N)) + basisTrace (σ*(jy N*A))) := by
    calc
      _ = basisTrace (σ * (A*jz N - jz N*A)) := by rw [h,mul_scalar,trace_smul]
      _ = basisTrace ((jz N * σ - σ * jz N)*A) := by
        rw [mul_sub,sub_mul,trace_sub,trace_sub,←mul_assoc,cyclic (σ*A),mul_assoc,
          mul_assoc]
      _ = _ := by
        change basisTrace ((jz N * state N p 0 - state N p 0 * jz N)*A) = _
        rw [score,scalar_mul,trace_smul,add_mul,trace_add,mul_assoc (jy N),cyclic (jy N)]
        simp only [mul_assoc,σ]
  rw [mul_comm (p:ℂ),mul_assoc] at he
  have hh := congrArg Complex.re (mul_left_cancel₀ Complex.I_ne_zero he)
  simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.add_re,mean,σ] using hh

theorem score_at_time (h : H.toLinearMap.IsSymmetric) (hc : Commute H (jz N)) (v t p : ℝ) :
    mean (output H p t) (jx N) =
      p * (mean (state N p 0) (translate H (transverse N 1 v) t*jy N) +
        mean (state N p 0) (jy N*translate H (transverse N 1 v) t)) := by
  rw [output,after_mean]
  apply score_identity
  have hh := (SpinLimit.transverse_brackets N 1 v).1
  rw [Complex.ofReal_one,one_mul] at hh
  have he := congrArg (fun A => translate H A t) hh
  simpa only [translate_sub,translate_mul h,translate_unchanged h hc,translate_smul] using he

theorem scored_square (σ : Op N) (ha : star A = A) (hb : star B = B) (x y : ℝ) :
    mean σ (star ((x:ℂ) • A - (y:ℂ) • B) * ((x:ℂ) • A - (y:ℂ) • B)) =
      x^2 * mean σ (A^2) + y^2 * mean σ (B^2) -
        x*y*(mean σ (A*B)+mean σ (B*A)) := by
  rw [star_sub ((x:ℂ) • A) ((y:ℂ) • B),star_smul (x:ℂ) A,star_smul (y:ℂ) B,
    show star (x:ℂ) = (x:ℂ) from Complex.conj_ofReal x,
    show star (y:ℂ) = (y:ℂ) from Complex.conj_ofReal y,ha,hb]
  simp only [sq,sub_mul,mul_sub,scalar_mul,mul_scalar,mean_sub,mean_scale]
  ring

def orthogonal (H : Op N) (p t : ℝ) :=
  (p:ℂ) • translate H (transverse N 1 (-cross (output H p t))) t -
    (magnetization (output H p t):ℂ) • jy N

theorem residual_identity (hn : 2 ≤ N) (h : H.toLinearMap.IsSymmetric)
    (hc : Commute H (jz N)) (hp : 0 ≤ p) (hu : p ≤ 1) (t : ℝ) :
    let ρ := output H p t
    p^2 * spinDet ρ = magnetization ρ^2 +
      (4/(N:ℝ))*prepared (state N p 0) (orthogonal H p t)^2 := by
  have hN : 0 < N := by omega
  have hx : 0 < (N:ℝ) := by positivity
  let ρ := output H p t
  let A := transverse N 1 (-cross ρ)
  have hy : star (jy N) = jy N :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (transverse_symmetric 1 0)
  have ha : star (translate H A t) = translate H A t := by
    rw [←translate_star,show star A = A from
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (transverse_symmetric _ _)]
  have hv : mean (state N p 0) ((jy N)^2) = N/4 := by
    rw [jy,initial_noise hn hp hu]
    ring
  have hq : mean ρ ((jz N)^2) = N/4 := by
    rw [show ρ=output H p t from rfl,output,after_mean,translate_unchanged h (hc.pow_right 2),
      ←PathQuench.transverse_z,initial_noise hn hp hu]
    ring
  have hd : 4/(N:ℝ) * mean (state N p 0) ((translate H A t)^2) = spinDet ρ := by
    rw [sq,←translate_mul h,←sq,←after_mean]
    change 4/(N:ℝ)*mean ρ (A^2) = _
    rw [show A=transverse N 1 (-cross ρ) by rfl,transverse_normalized,secondZ_eq hN hq,spinDet]
    ring
  have hs := score_at_time h hc (-cross ρ) t p
  change mean ρ (jx N) = p * (mean (state N p 0) (translate H A t * jy N) +
    mean (state N p 0) (jy N * translate H A t)) at hs
  change p^2 * spinDet ρ = magnetization ρ^2 + (4/(N:ℝ))*prepared _ _ ^ 2
  rw [prepared_sq (product_density _ hp hu).positive,orthogonal,scored_square _ ha hy,hv,←hd]
  change p^2 * _ = magnetization ρ^2 + (4/(N:ℝ)) * (p^2 * _ + magnetization ρ^2 * _ -
    p*magnetization ρ*(mean (state N p 0) (translate H A t * jy N) +
      mean (state N p 0) (jy N * translate H A t)))
  rw [mul_comm p (magnetization ρ),mul_assoc (magnetization ρ),←hs,magnetization]
  field_simp
  ring

theorem score_floor (hn : 2 ≤ N) (h : H.toLinearMap.IsSymmetric)
    (hc : Commute H (jz N)) (hp : 0 ≤ p) (hu : p ≤ 1) (t : ℝ) :
    magnetization (output H p t)^2 ≤ p^2*spinDet (output H p t) := by
  rw [residual_identity hn h hc hp hu t]
  exact le_add_of_nonneg_right (by positivity)

end Squeezing.DiffuseSpin
