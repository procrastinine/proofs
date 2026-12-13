module

public import Squeezing.GraphEnergyGaussianBalanceScalar

@[expose] public section

/-!
# Removing a quadratic term in the conserved charge

A charge-one operator raises the charge by one, so the change in the
quadratic energy includes a half-step correction. This identity identifies
the centered drift exactly with a commutator.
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


def shift (N : ℕ) (a q : ℝ) := a/N*q + a/(2*N)

def band (w : Magnet N) (a : ℝ) := bias w a + ((a/(2*N):ℝ):ℂ) • (1:Op N)

def remainder (w : Magnet N) (a : ℝ) :=
  driftError w a - ((a/(2*N):ℝ):ℂ) • w.A

def regularPart (w : Magnet N) (a : ℝ) :=
  w.H - ((a/(2*N):ℝ):ℂ) • (w.Q*w.Q)

theorem shift_eq (N : ℕ) (a q : ℝ) : shift N a q = a/N*(q+1/2) := by
  rw [shift]
  ring

theorem commutator (w : Magnet N) (a : ℝ) :
    regularPart w a * w.A - w.A * regularPart w a = remainder w a := by
  have hr : w.Q*w.A = w.A + w.A*w.Q := sub_eq_iff_eq_add.mp w.raises
  unfold regularPart remainder driftError bias Magnet.D Magnet.deriv
  rw [sub_mul,mul_sub,smul_left,smul_right,mul_assoc w.Q,hr,mul_add,←mul_assoc w.Q,
    hr,add_mul,←mul_assoc w.A w.Q,smul_right,
    show a/(N:ℝ) = a/(2*N)+a/(2*N) by ring,Complex.ofReal_add]
  module

theorem commutator_of_split {K : Op N} (h : w.H = ((a/(2*N):ℝ):ℂ) • (w.Q*w.Q) + K) :
    remainder w a = K*w.A-w.A*K := by
  rw [←commutator,regularPart,h,add_sub_cancel_left]

theorem band_level (f : w.Frame) (a : ℝ) (i : f.ι) :
    band w a (f.B i) = (shift N a (f.charge i):ℂ) • f.B i := by
  rw [band,bias,add_apply,smul_apply,f.hq,smul_smul,smul_apply,
    show (1:Op N) (f.B i) = f.B i from rfl,←add_smul,
    shift,Complex.ofReal_add,Complex.ofReal_mul]

theorem remainder_entry (f : w.Frame) (a : ℝ) (i j : f.ι) :
    f.entry (remainder w a) i j =
      ((f.E j-f.E i-shift N a (f.charge i):ℝ):ℂ) * f.entry w.A i j := by
  have he : f.entry (remainder w a) i j = f.entry (driftError w a) i j -
      ((a/(2*N):ℝ):ℂ)*f.entry w.A i j := by
    rw [remainder,Magnet.Frame.entry,sub_apply,smul_apply,inner_sub_right,inner_smul_right]
    rfl
  rw [he,drift_entry,shift,sub_add_eq_sub_sub,←sub_mul,←Complex.ofReal_sub]


end Squeezing.GraphEnergy.Gaussian.Balance
