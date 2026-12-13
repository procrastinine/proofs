module

public import Squeezing.MixedLaw

@[expose] public section

/-!
# Density operators for the twisted spin mixture

All expectations below are ordinary traces on the finite spin space.
In particular the mean is taken before squaring it in a variance or
a spin squeezing ratio.
-/

noncomputable section
namespace Squeezing.Mixed

open ChainOperators HybridProduct Exchange ThermalQuench SignedReadout
open HybridGibbs Conjecture GuardHilbert SpinBath
open scoped InnerProductSpace

variable {N : ℕ} {p : ℝ} {w : Config N → ℝ}

/-- Rank-one projector onto a unit vector. -/
def projector (v : Space N) : Op N := InnerProductSpace.rankOne ℂ v v

def mixture (w : Config N → ℝ) (μ : ℝ) : Op N :=
  ∑ b, (w b : ℂ) • projector (twisted b μ)

def state (N : ℕ) (p μ : ℝ) : Op N := mixture (law p) μ

def mean (ρ A : Op N) : ℝ := (basisTrace (ρ*A)).re

def noise (ρ A : Op N) : ℝ := mean ρ (A^2) - mean ρ A ^ 2

def Witness (ρ : Op N) (q : ℝ) : Prop :=
  let X := mean ρ (jx N)
  let Y := mean ρ (jy N)
  let Z := mean ρ (jz N)
  let M := X^2+Y^2+Z^2
  0 < M ∧ ∃ u v r : ℝ, u^2+v^2+r^2=1 ∧ u*X+v*Y+r*Z=0 ∧
    N * noise ρ ((u:ℂ) • jx N + transverse N v r) ≤ q*M

theorem twisted_coord (b x : Config N) (μ : ℝ) :
    twisted b μ x = OAT.ketPhase μ (bathCharge x) * ket b x := by
  rw [ket_coord]
  change (∏ i, basisPhase (b i) (x i)) * (OAT.ketPhase μ (bathCharge x)*plusX N x) = _
  ring

theorem twisted_norm (b : Config N) (μ : ℝ) : ‖twisted b μ‖ = 1 := by
  have hf (x : Config N) : ‖twisted b μ x‖ = ‖ket b x‖ := by
    rw [twisted_coord,norm_mul,OAT.ketPhase]
    simp only [Complex.norm_exp,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.neg_im,
      Complex.ofReal_im,neg_zero,zero_mul,mul_zero,sub_zero,Real.exp_zero,one_mul]
  have he : ‖twisted b μ‖^2 = ‖ket b‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp_rw [hf]
  rw [ket_norm] at he
  nlinarith only [he,norm_nonneg (twisted b μ)]

theorem twisted_initial (b : Config N) : twisted b 0 = ket b := by
  apply PiLp.ext
  intro x
  simp [twisted_coord,OAT.ketPhase]

theorem projector_apply (v x : Space N) : projector v x = ⟪v,x⟫_ℂ • v :=
  InnerProductSpace.rankOne_apply _ _ _

theorem projector_trace (v : Space N) (A : Op N) :
    basisTrace (projector v * A) = ⟪v,A v⟫_ℂ := by
  rw [trace_eq]
  exact LinearMap.trace_smulRight ((innerSL ℂ v).comp A).toLinearMap v

theorem mixture_trace (w : Config N → ℝ) (μ : ℝ) (A : Op N) :
    basisTrace (mixture w μ * A) = ∑ b, (w b : ℂ) * ⟪twisted b μ,A (twisted b μ)⟫_ℂ := by
  rw [mixture,Finset.sum_mul,trace_eq,ContinuousLinearMap.toLinearMap_sum,map_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [←projector_trace,trace_eq]
  exact map_smul (LinearMap.trace ℂ (Space N)) (w b:ℂ)
    (projector (twisted b μ) * A).toLinearMap

theorem mixture_mean (w : Config N → ℝ) (μ : ℝ) (A : Op N) :
    mean (mixture w μ) A = average w (fun b => expval A (twisted b μ)) := by
  simp only [mean,mixture_trace,Complex.re_sum,Complex.re_ofReal_mul,average,expval]

theorem Signs.trace (h : Signs w p) (μ : ℝ) : basisTrace (mixture w μ) = 1 := by
  rw [←mul_one (mixture w μ),mixture_trace]
  have he (b : Config N) : ⟪twisted b μ,twisted b μ⟫_ℂ = 1 := by
    simp [inner_self_eq_norm_sq_to_K,twisted_norm]
  simp only [one_apply_eq_self,he,mul_one,←Complex.ofReal_sum,h.total,Complex.ofReal_one]

theorem Signs.positive (h : Signs w p) (μ : ℝ) (x : Space N) :
    0 ≤ (⟪x,mixture w μ x⟫_ℂ).re := by
  rw [mixture,sum_apply,inner_sum,Complex.re_sum]
  apply Finset.sum_nonneg
  intro b _
  rw [smul_apply,projector_apply,inner_smul_right,inner_smul_right,Complex.re_ofReal_mul,
    ←inner_conj_symm (twisted b μ) x]
  exact mul_nonneg (h.nonneg b) (by
    rw [←Complex.normSq_eq_conj_mul_self,Complex.ofReal_re]
    exact Complex.normSq_nonneg _)

theorem symmetric (w : Config N → ℝ) (μ : ℝ) : (mixture w μ).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪mixture w μ x,y⟫_ℂ = ⟪x,mixture w μ y⟫_ℂ
  simp only [mixture,sum_apply,smul_apply,projector_apply,sum_inner,inner_sum,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal,inner_conj_symm]
  apply Finset.sum_congr rfl
  intro _ _
  ring

end Squeezing.Mixed
