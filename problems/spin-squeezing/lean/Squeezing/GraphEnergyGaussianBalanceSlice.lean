module

public import Squeezing.GraphEnergyGaussianBalanceLimits

@[expose] public section

/-!
# Charge projections and the raising step

The projection onto a given charge depends only on that charge operator.
In particular it commutes with every operator preserving charge, including
operators which need not commute with the Hamiltonian.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

open GibbsSymmetry RotationSpectrum.Radius

variable {N : ℕ} {w : Magnet N} {β a D : ℝ}
open Finset
variable {m : ℝ}
variable {X Y T : Op N}


def slice (f : w.Frame) (q : ℝ) :=
  Velocity.spectral f.B (fun i => if f.charge i = q then 1 else 0)

theorem slice_level (f : w.Frame) (q : ℝ) (i : f.ι) :
    slice f q (f.B i) = if f.charge i = q then f.B i else 0 := by
  rw [slice,Velocity.spectral_level]
  split <;> simp

theorem slice_star (f : w.Frame) (q : ℝ) : star (slice f q) = slice f q :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (fun u v => (Velocity.spectral_move _ _ u v).symm)

theorem slice_sq (f : w.Frame) (q : ℝ) : slice f q * slice f q = slice f q := by
  apply Velocity.on_basis f.B
  intro i
  rw [mul_apply_eq_comp,slice_level]
  split
  · rw [slice_level,ite_eq_left (by assumption)]
  exact map_zero _

theorem slice_eigen (f : w.Frame) (q : ℝ) {v : Space N} {x : ℝ}
    (h : w.Q v = (x:ℂ) • v) :
    slice f q v = if x=q then v else 0 := by
  apply f.B.repr.injective
  ext i
  rw [f.B.repr_apply_apply,f.B.repr_apply_apply,slice,Velocity.spectral_coeff]
  have he : ⟪w.Q (f.B i),v⟫_ℂ = ⟪f.B i,w.Q v⟫_ℂ := w.hQ _ _
  rw [f.hq,h,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at he
  rcases eq_or_ne ⟪f.B i,v⟫_ℂ 0 with hz|hz
  · by_cases hq : x=q <;> simp [hz,hq]
  have ha : f.charge i = x := Complex.ofReal_injective (mul_right_cancel₀ hz he)
  rw [ha]
  split <;> simp

theorem slice_commute (f : w.Frame) (q : ℝ) (h : Commute w.Q T) :
    Commute (slice f q) T := by
  change slice f q*T = T*slice f q
  apply Velocity.on_basis f.B
  intro i
  have he : w.Q (T (f.B i)) = (f.charge i:ℂ) • T (f.B i) := by
    rw [←mul_apply_eq_comp,h.eq,mul_apply_eq_comp,f.hq,map_smul]
  rw [mul_apply_eq_comp,mul_apply_eq_comp,slice_eigen f q he,slice_level]
  split <;> simp

theorem slice_raise (f : w.Frame) (q : ℝ) :
    slice f (q+1)*w.A = w.A*slice f q := by
  apply Velocity.on_basis f.B
  intro i
  have he : w.Q (w.A (f.B i)) = ((f.charge i+1:ℝ):ℂ) • w.A (f.B i) := by
    rw [Complex.ofReal_add]
    exact charge_step (Charged.one w.raises) (f.hq i)
  rw [mul_apply_eq_comp,mul_apply_eq_comp,slice_eigen f _ he,slice_level]
  by_cases hi : f.charge i = q
  · simp [hi]
  rw [ite_eq_right hi,ite_eq_right (fun h => hi (add_right_cancel h)),map_zero]

theorem slice_tilt (f : w.Frame) (β a q : ℝ) :
    tilt w β a * slice f q = (slope N β a q:ℂ) • slice f q := by
  apply Velocity.on_basis f.B
  intro i
  rw [mul_apply_eq_comp,smul_apply,slice_level]
  split
  · next h => rw [tilt_diagonal f,h];rfl
  simp


end Squeezing.GraphEnergy.Gaussian.Balance
