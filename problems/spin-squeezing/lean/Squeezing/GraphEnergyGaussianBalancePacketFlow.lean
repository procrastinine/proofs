module

public import Squeezing.GraphEnergyGaussianBalancePacketLaw

@[expose] public section

/-!
# Removing the quadratic phase from a moving Gibbs amplitude

The regular part of the energy and the charge have a simultaneous
basis. Evolving the amplitude by the regular part changes its phases,
while its product with its adjoint is exactly the Gibbs state.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

open GibbsSymmetry RotationSpectrum.Radius
open Finset
open GraphSpin (P P_commute P_idem P_hermitian P_mul casimir_P spin)
namespace Packet

variable {N j k l : ℕ}

variable {T A X Y B : Op N} {w : Magnet N} {β a z : ℝ}

open ChargeWave (phase_add norm_phase phase_lipschitz)
variable {f : w.Frame} {t : ℝ}


theorem diagonal_star (f : w.Frame) (T : Op N) (g : f.ι → ℂ)
    (h : ∀ i, T (f.B i) = g i • f.B i) (i : f.ι) :
    star T (f.B i) = (starRingEnd ℂ) (g i) • f.B i := by
  apply f.B.repr.injective
  ext j
  rw [f.B.repr_apply_apply,f.B.repr_apply_apply,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,h,inner_smul_left,inner_smul_right]
  rcases eq_or_ne j i with rfl | hji
  · rfl
  rw [f.B.orthonormal.2 hji,mul_zero,mul_zero]

theorem diagonal_move (f : w.Frame) (T : Op N) (g : f.ι → ℂ)
    (h : ∀ i, T (f.B i) = g i • f.B i) (i : f.ι) (x : Space N) :
    ⟪f.B i,T x⟫_ℂ = g i * ⟪f.B i,x⟫_ℂ := by
  have he : ⟪f.B i,T x⟫_ℂ = ⟪star T (f.B i),x⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  rw [he,diagonal_star f T g h,inner_smul_left,starRingEnd_self_apply]

theorem Law.density (h : Law f β T) : T*star T = base w.H β := by
  choose g hg hw using h
  apply Velocity.on_basis f.B
  intro i
  rw [mul_apply_eq_comp,diagonal_star f T g hg,map_smul,hg,smul_smul,
    mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hw,base,mul_apply_eq_comp,
    root_diagonal f,map_smul,root_diagonal f,smul_smul,←Complex.ofReal_mul,
    Real.mul_self_sqrt (f.prob_pos _ _).le]

def free (f : w.Frame) (a : ℝ) (i : f.ι) :=
  f.E i - a/(2*N) * f.charge i^2

def motion (w : Magnet N) (a t : ℝ) := propagator (regularPart w a) t

def amplitude (w : Magnet N) (β a t : ℝ) := motion w a t * gibbsRoot w.H β

theorem free_diagonal (f : w.Frame) (a : ℝ) (i : f.ι) :
    regularPart w a (f.B i) = (free f a i:ℂ) • f.B i := by
  rw [regularPart,sub_apply,f.hE,smul_apply,mul_apply_eq_comp,f.hq,map_smul,f.hq,
    smul_smul,smul_smul,←sub_smul,free,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_pow,sq,mul_assoc]

theorem motion_diagonal (f : w.Frame) (a t : ℝ) (i : f.ι) :
    motion w a t (f.B i) = ChargeWave.phase (-t*free f a i) • f.B i := by
  apply exp_eigen
  change (-Complex.I*(t:ℂ)) • regularPart w a (f.B i) = _
  rw [free_diagonal f,smul_smul]
  congr 1
  push_cast
  ring

theorem amplitude_diagonal (f : w.Frame) (β a t : ℝ) (i : f.ι) :
    amplitude w β a t (f.B i) =
      ((Real.sqrt (f.prob β i):ℂ)*ChargeWave.phase (-t*free f a i)) • f.B i := by
  rw [amplitude,mul_apply_eq_comp,root_diagonal f,map_smul,motion_diagonal f,smul_smul]

theorem amplitude_law (f : w.Frame) (β a t : ℝ) : Law f β (amplitude w β a t) := by
  intro i
  refine ⟨_,amplitude_diagonal f β a t i,?_⟩
  rw [norm_mul,norm_phase,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (f.prob_pos _ _).le]

theorem amplitude_star (w : Magnet N) (β a t : ℝ) :
    star (amplitude w β a t) = amplitude w β a (-t) := by
  let f := w.frame
  apply Velocity.on_basis f.B
  intro i
  rw [diagonal_star f _ _ (amplitude_diagonal f β a t),amplitude_diagonal f,
    map_mul,Complex.conj_ofReal,ChargeWave.phase,ChargeWave.phase,←Complex.exp_conj,map_mul,Complex.conj_I,
    Complex.conj_ofReal]
  push_cast
  congr 3
  ring

theorem amplitude_zero (w : Magnet N) (β a : ℝ) :
    amplitude w β a 0 = gibbsRoot w.H β := by
  apply Velocity.on_basis w.frame.B
  intro i
  rw [amplitude_diagonal w.frame,root_diagonal w.frame,neg_zero,zero_mul,ChargeWave.phase,
    Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one]

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
