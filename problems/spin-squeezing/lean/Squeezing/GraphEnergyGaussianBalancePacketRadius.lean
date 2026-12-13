module

public import Squeezing.GraphEnergyGaussianBalancePacketLaw
public import Squeezing.GraphEnergyGaussianMoments

@[expose] public section

/-!
# Bounding the mass on short spin ladders

A single quadratic spin concentration estimate controls the discarded
mass. An exponential moment of the charge then controls the error
introduced by weighting this mass with the squared charge.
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


theorem length_gap (hn : 0 < N) (m : ℝ)
    (hl : GraphSpin.value N l ≤ N*(N*m^2/2)) :
    N*m^4/4 ≤ Gaussian.level N l m^2 := by
  rw [Gaussian.level,mul_pow,div_pow,step_sq]
  have hp : 0 < (N:ℝ) := by positivity
  apply le_trans (b:=(N:ℝ)⁻¹ / (N:ℝ)^2 * ((N:ℝ)^2*m^2/2)^2)
  · apply le_of_eq
    field_simp
    ring
  have hv : (N:ℝ)^2*m^2/2 ≤ (N:ℝ)^2*m^2-GraphSpin.value N l := by linarith
  rw [sub_sq_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hv _) (by positivity)

theorem radius_gap (hn : 0 < N) (m : ℝ) (T : Op N) :
    N*m^4/4 * hs (short N (N*m^2/2) * T)^2 ≤ hs (Gaussian.radial N m * T)^2 := by
  rw [short,scale_rows,mul_sum,←rows (Gaussian.radial N m * T)]
  apply sum_le_sum
  intro l _
  have hp : P N l * Gaussian.radial N m = (Gaussian.level N l m:ℂ) • P N l :=
    ContinuousLinearMap.ext (Gaussian.project_level _ _)
  rw [←mul_assoc (P N l),hp,GibbsSymmetry.scalar_mul,hs_smul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs]
  split
  · rw [one_pow,one_mul]
    exact mul_le_mul_of_nonneg_right (length_gap hn m (by assumption)) (sq_nonneg _)
  rw [zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero]
  positivity

theorem short_idem (N : ℕ) (R : ℝ) : short N R * short N R = short N R := by
  apply P_ext
  intro l
  rw [short,mul_assoc,scale_P,GibbsSymmetry.mul_scalar,scale_P]
  split <;> simp only [Complex.ofReal_one,one_coeff,Complex.ofReal_zero,zero_coeff]

theorem short_norm (N : ℕ) (R : ℝ) : ‖short N R‖ ≤ 1 := by
  have hh := CStarRing.norm_star_mul_self (x:=short N R)
  rw [show star (short N R) = short N R from scale_star _ _,short_idem] at hh
  nlinarith

variable {f : w.Frame} {G : Mat N} {D R : ℝ}

theorem Law.short_cost (h : Law f β T) (hq : w.Q = jz N) (R : ℝ) (hn : 0 < N) (hz : 0 < z)
    (ht : ∑ i, f.prob β i * Real.exp (z*charge f i^2) ≤ Real.exp (D*rate G)) :
    shortMass R T ≤ (1+cost D z * rate G) * hs (short N R*T)^2 + cost D z * Gaussian.step N^2 := by
  have he := h.charge_sum hq (short N R) (fun q => 1+q^2)
  have hu (i : f.ι) : ‖short N R (f.B i)‖^2 ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (((short N R).le_opNorm _).trans
      (by rw [f.B.norm_eq_one,mul_one]; exact short_norm _ _))
  have hm := weighted_moment f hn hz ht (fun i => ‖short N R (f.B i)‖^2)
    (fun _ => sq_nonneg _) hu
  rw [shortMass,sqNorm]
  simp only [normWeight]
  rw [he,h.hs_weight]
  simp only [add_mul,one_mul,mul_add,sum_add_distrib]
  linarith only [hm]


end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
