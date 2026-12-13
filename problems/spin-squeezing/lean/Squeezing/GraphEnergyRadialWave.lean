module

public import Squeezing.GraphEnergyRadialLinear
public import Squeezing.SpectrumFourier

@[expose] public section

/-!
# Fourier tests with an arbitrary bounded function of the charge
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open Gaussian (step step_pos step_normal step_le)
open MeanField Sharp
variable {P : Mat N} {u v c m L : ℝ}
  {b : OrthonormalBasis ι ℂ (Space N)} {g q : ι → ℝ} {f d : ℝ → ℝ → ℝ}

open HybridGibbs Mixed MixedNoise Velocity.Pointer
open Gaussian (radial radial_symm radialCost)
open Layer.Thermal (pressure Ordered)

open RotationSpectrum (Wave)
variable {α : ℝ → ℝ} {s t : ℝ}

def probe (w : Wave) (α : ℝ → ℝ) (t x z : ℝ) := α z * w.probe t x
def probeDiff (w : Wave) (α : ℝ → ℝ) (t x z : ℝ) := α z * w.slope t x

def testCost (t : ℝ) := 1 + |t| + t^2

theorem wave_test (w : Wave) (ha : ∀ z, |α z| ≤ 1) (ht : |s| ≤ |t|) :
    Test (probe w α s) (probeDiff w α s) (testCost t) := by
  have hs := w.smooth ht
  constructor
  · intro x z
    rw [probe,abs_mul]
    exact ((mul_le_of_le_one_left (abs_nonneg _) (ha _)).trans
      (hs.bounded x)).trans (by unfold testCost; linarith only [abs_nonneg t,sq_nonneg t])
  · intro x z
    rw [probeDiff,abs_mul]
    exact ((mul_le_of_le_one_left (abs_nonneg _) (ha _)).trans
      (hs.bound x)).trans (by unfold testCost; linarith only [sq_nonneg t])
  · exact fun x z => (hs.diff x).const_mul _
  intro x y z
  rw [probeDiff,probeDiff,←mul_sub,abs_mul]
  refine ((mul_le_of_le_one_left (abs_nonneg _) (ha _)).trans (hs.lip y x)).trans ?_
  rw [sq_abs]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (abs_nonneg _)

def wave (N : ℕ) (u m : ℝ) (g q : ι → ℝ) (w : Wave) (α : ℝ → ℝ) (t : ℝ) :=
  ∑ i, law g (-1) i * α (q i*step N) * w.f (t*yCoord N u m (g i))

def velocity (N : ℕ) (u m : ℝ) (g q : ι → ℝ) (w : Wave) (α : ℝ → ℝ) (t : ℝ) :=
  ∑ i, law g (-1) i * α (q i*step N) *
    (w.v (t*yCoord N u m (g i)) * yCoord N u m (g i))

theorem wave_diff (N : ℕ) (u m : ℝ) (g q : ι → ℝ) (w : Wave) (α : ℝ → ℝ) (t : ℝ) :
    HasDerivAt (wave N u m g q w α) (velocity N u m g q w α t) t := by
  unfold wave velocity
  refine HasDerivAt.fun_sum (A:=fun i x => law g (-1) i * α (q i*step N) *
    w.f (x*yCoord N u m (g i))) ?_
  intro i _
  exact ((w.df _).comp t (((hasDerivAt_id' t).mul_const (yCoord N u m (g i))).congr_deriv
    (one_mul _))).const_mul _

theorem wave_residual (N : ℕ) (u m : ℝ) (g q : ι → ℝ) (w : Wave) (α : ℝ → ℝ) (t : ℝ) :
    linearError N u m g q (probe w α t) (probeDiff w α t) =
      velocity N u m g q w α t + lengthVariance u m * t * wave N u m g q w α t := by
  simp only [linearError,sample,probe,probeDiff,Wave.probe,Wave.slope,velocity,wave,
    Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

def interpolation (N : ℕ) (u m : ℝ) (g q : ι → ℝ) (w : Wave) (α : ℝ → ℝ) (t x : ℝ) :=
  Real.exp (((x*t)^2-t^2)*lengthVariance u m/2) * wave N u m g q w α (x*t)

theorem interpolation_diff (N : ℕ) (u m : ℝ) (g q : ι → ℝ) (w : Wave) (α : ℝ → ℝ) (t x : ℝ) :
    HasDerivAt (interpolation N u m g q w α t)
      (t*Real.exp (((x*t)^2-t^2)*lengthVariance u m/2) *
        linearError N u m g q (probe w α (x*t)) (probeDiff w α (x*t))) x := by
  have hl := ((hasDerivAt_id' x).mul_const t).congr_deriv (one_mul _)
  have hh := ((((hl.pow 2).sub_const (t^2)).mul_const (lengthVariance u m)).div_const 2).exp
  have hm := (wave_diff N u m g q w α _).comp x hl
  apply (hh.mul hm).congr_deriv
  rw [wave_residual]
  simp only [Function.comp_apply,Pi.pow_apply,show 2-1 = (1:ℕ) by decide,
    pow_one,Nat.cast_ofNat]
  ring


end Squeezing.GraphEnergy.Radial
