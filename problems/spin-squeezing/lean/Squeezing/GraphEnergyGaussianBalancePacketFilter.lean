module

public import Squeezing.GraphEnergyGaussianBalancePacketRows

@[expose] public section

/-!
# A regularized length at the endpoint of each charge ladder

Subtracting the charge magnitude and one lattice step from the radius
gives a Lipschitz weight bounded by the raising amplitude in units of
the charge spacing. The missing part costs only two charge moments.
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


def radius (N l : ℕ) := Real.sqrt (GraphSpin.value N l) * Gaussian.step N

def lengthWeight (N l : ℕ) := 1 + radius N l

def gate (N j l : ℕ) :=
  max (radius N l - (|coordinate N j| + Gaussian.step N)) 0

theorem radius_nonneg (N l : ℕ) : 0 ≤ radius N l := by
  unfold radius Gaussian.step
  positivity

theorem gate_nonneg (N j l : ℕ) : 0 ≤ gate N j l := le_max_right _ _

theorem gate_lip (hn : 0 < N) (j l : ℕ) :
    |gate N j l - gate N (j+1) l| ≤ Gaussian.step N := by
  have hs := step_pos hn
  unfold gate
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [sub_sub_sub_cancel_left,add_sub_add_right_eq_sub,abs_sub_comm]
  apply (abs_abs_sub_abs_le_abs_sub _ _).trans
  rw [coordinate_next N j,sub_add_cancel_left,abs_neg,abs_of_pos hs]

theorem gate_gap (hn : 0 < N) (j l : ℕ) :
    |lengthWeight N l-gate N j l| ≤ 2+|coordinate N j| := by
  have h₀ := abs_nonneg (coordinate N j)
  have h₁ := step_pos hn
  have h₂ := step_le hn
  have h₃ := radius_nonneg N l
  rw [abs_le,lengthWeight,gate]
  rcases le_total (radius N l - (|coordinate N j|+Gaussian.step N)) 0 with h|h
  · rw [max_eq_right h]
    constructor <;> linarith
  rw [max_eq_left h]
  constructor <;> linarith

theorem soft_square (u x : ℝ) :
    max (Real.sqrt u-(|x|+1)) 0 ^2 ≤ Real.sqrt (u-x*(x+1)) ^2 := by
  rcases le_or_gt (Real.sqrt u-(|x|+1)) 0 with h|h
  · rw [max_eq_right h,zero_pow (by decide)]
    exact sq_nonneg _
  rw [max_eq_left h.le]
  have hu : 0 < u := Real.sqrt_pos.mp (by linarith only [h,abs_nonneg x])
  have he : (Real.sqrt u-(|x|+1))^2 ≤ u-x*(x+1) := by
    nlinarith only [Real.sq_sqrt hu.le,sq_abs x,le_abs_self x,abs_nonneg x,
      mul_nonneg h.le (by positivity : 0 ≤ |x|+1)]
  exact he.trans_eq (Real.sq_sqrt ((sq_nonneg _).trans he)).symm

theorem gate_edge (hn : 0 < N) (j l : ℕ) : gate N j l ^2 ≤ N * edge N j l ^2 := by
  have hs := step_pos hn
  have h (x : ℝ) : max (x*Gaussian.step N) 0 = max x 0 * Gaussian.step N := by
    rw [max_mul_of_nonneg _ _ hs.le,zero_mul]
  rw [gate,radius,coordinate,abs_mul,abs_of_pos hs,mul_comm (Gaussian.step N),
    ←add_one_mul,←sub_mul,h,mul_pow,step_sq,edge,div_pow]
  have he := soft_square (GraphSpin.value N l) (site N j)
  apply (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (N:ℝ)⁻¹)).trans_eq
  field_simp

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
