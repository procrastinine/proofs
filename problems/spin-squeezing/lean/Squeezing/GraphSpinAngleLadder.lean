module

public import Squeezing.GraphSpinAngleIdentity
public import Squeezing.GraphEnergyGaussianBalancePacketSupport

@[expose] public section

/-!
# The physical spin on the common multiplicity space
-/

noncomputable section
namespace Squeezing.GraphSpin.Angle
variable {S q a b : ℝ} {d i j k l N : ℕ}

open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture
  GraphEnergy GraphEnergy.Sharp SpinTraces OAT Mixed
open Complex (I)
open scoped InnerProductSpace
variable {H T L R : Op N} {A B : Single} {W : Mat N}

open ProductEnergy (raising)
open GibbsSymmetry
open GraphEnergy.Gaussian.Balance (site_next site_injective)
open GraphEnergy.Gaussian.Balance.Packet (C C_star C_idem C_charge P_star P_C D edge Ladders)
local notation "chargeAt" => GraphEnergy.Gaussian.Balance.site
variable (s : Ladders N)

def mapTo (j l : ℕ) := s.U j * P N l

def record (T : Op N) (j r l : ℕ) := star (mapTo s j r) * T * mapTo s j l

theorem charge_map (j l : ℕ) :
    jz N * mapTo s j l = (chargeAt N j:ℂ) • mapTo s j l := by
  rw [mapTo,←mul_assoc,s.charge,scalar_mul]

theorem length_map (j l : ℕ) :
    casimir N * mapTo s j l = (value N l:ℂ) • mapTo s j l := by
  rw [mapTo,←(s.commutes j l).eq,←mul_assoc,casimir_P,scalar_mul]

theorem raising_eq (hn : 0 < N) :
    raising N = (N:ℂ) • RotationSpectrum.Spin.plane N 1 := by
  simp [RotationSpectrum.Spin.plane,RotationSpectrum.Spin.bare,
    raising,smul_smul,Nat.cast_ne_zero.mpr hn.ne']

theorem edge_eq (hn : 0 < N) (j l : ℕ) :
    (N:ℂ) * (edge N j l:ℂ) = (step (spin N l) (chargeAt N j):ℂ) := by
  rw [←Complex.ofReal_natCast,←Complex.ofReal_mul,edge,mul_div_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)]
  rfl

theorem raise_map (hn : 0 < N) (j : ℕ) (_hl : l ≤ N) :
    raising N * mapTo s j l =
      (step (spin N l) (chargeAt N j):ℂ) • mapTo s (j+1) l := by
  rw [raising_eq hn,mapTo,mapTo,scalar_mul,←mul_assoc,s.raise,mul_assoc,GraphEnergy.Gaussian.Balance.Packet.D_P,
    mul_scalar,smul_smul,edge_eq hn]

theorem lower_map (hn : 0 < N) (j : ℕ) (_hl : l ≤ N) :
    star (raising N) * mapTo s (j+1) l =
      (step (spin N l) (chargeAt N j):ℂ) • mapTo s j l := by
  rw [raising_eq hn,star_smul,star_natCast,mapTo,mapTo,scalar_mul,←mul_assoc,s.lower,mul_assoc,GraphEnergy.Gaussian.Balance.Packet.D_P,mul_scalar,smul_smul,edge_eq hn]

end Squeezing.GraphSpin.Angle
