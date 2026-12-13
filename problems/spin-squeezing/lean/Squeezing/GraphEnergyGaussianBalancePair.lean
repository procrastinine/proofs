module

public import Squeezing.GraphEnergyGaussianBalanceResolution

@[expose] public section

/-!
# Pairing a charge block with its adjoint

A joint measurement on the left of the Gibbs square root and the
same measurement on the right give adjoint blocks at fixed charge.
Averaging the squared amplitudes of each pair lets the transition
error compare the corresponding raising and lowering intensities.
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
variable {ι : Type} [Fintype ι] {f : w.Frame}


def rms2 (x y : ℝ) := Real.sqrt ((x^2+y^2)/2)

theorem rms2_nonneg (x y : ℝ) : 0 ≤ rms2 x y := Real.sqrt_nonneg _

theorem rms2_sq (x y : ℝ) : rms2 x y ^ 2 = (x^2+y^2)/2 := Real.sq_sqrt (by positivity)

theorem rms2_comm (x y : ℝ) : rms2 x y = rms2 y x := by rw [rms2,rms2,add_comm]

theorem rms2_sub (x y u v : ℝ) :
    (rms2 x y-rms2 u v)^2 ≤ ((x-u)^2+(y-v)^2)/2 := by
  have hh : (x*u+y*v)/2 ≤ rms2 x y * rms2 u v := by
    apply le_of_sq_le_sq _ (mul_nonneg (rms2_nonneg _ _) (rms2_nonneg _ _))
    rw [mul_pow,rms2_sq,rms2_sq]
    linarith only [sq_nonneg (x*v-y*u)]
  rw [sub_sq,rms2_sq,rms2_sq]
  linarith only [hh]

theorem rms2_mul {z : ℝ} (hz : 0 ≤ z) (x y : ℝ) :
    rms2 (z*x) (z*y) = z*rms2 x y := by
  apply (sq_eq_sq₀ (rms2_nonneg _ _) (mul_nonneg hz (rms2_nonneg _ _))).mp
  rw [rms2_sq,mul_pow z (rms2 x y),rms2_sq]
  ring

def intensity (A X : Op N) := rms2 (hs (A*X)) (hs (A*star X))

theorem intensity_nonneg (A X : Op N) : 0 ≤ intensity A X := rms2_nonneg _ _

theorem intensity_sq (A X : Op N) :
    intensity A X ^ 2 = (hs (A*X)^2+hs (A*star X)^2)/2 := rms2_sq _ _

theorem hs_change (X Y : Op N) : |hs X-hs Y| ≤ hs (X-Y) := by
  let b := EuclideanSpace.basisFun (Exchange.Config N) ℂ
  rw [hs_columns b,hs_columns b,hs_columns b]
  exact abs_norm_sub_norm_le (hsColumns b X) (hsColumns b Y)

theorem hs_difference (A X Y : Op N) {z : ℝ} (hz : 0 ≤ z) :
    (hs (A*X)-z*hs (star A*star Y))^2 ≤ hs (A*X-(z:ℂ) • (Y*A))^2 := by
  have hh := hs_change (A*X) ((z:ℂ) • (Y*A))
  rw [hs_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz,
    ←hs_star (A:=Y*A),star_mul] at hh
  exact sq_le_sq.mpr (hh.trans_eq (abs_of_nonneg hs_nonneg).symm)

theorem edge_pair (A X Y : Op N) {z : ℝ} (hz : 0 ≤ z) :
    (intensity A X-z*intensity (star A) Y)^2 ≤
      (hs (A*X-(z:ℂ) • (Y*A))^2 + hs (A*star X-(z:ℂ) • (star Y*A))^2)/2 := by
  rw [intensity,intensity,rms2_comm (hs (star A*Y)),←rms2_mul hz]
  apply (rms2_sub _ _ _ _).trans
  have hh := hs_difference A (star X) (star Y) hz
  rw [star_star] at hh
  exact div_le_div_of_nonneg_right (add_le_add (hs_difference A X Y hz) hh) (by norm_num)


end Squeezing.GraphEnergy.Gaussian.Balance
