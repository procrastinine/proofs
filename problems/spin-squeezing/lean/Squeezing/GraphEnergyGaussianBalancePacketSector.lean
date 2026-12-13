module

public import Squeezing.GraphEnergyGaussianBalancePacket

@[expose] public section

/-!
# Joint sectors of spin length and charge

The charge projector defined in the computational basis agrees with
every joint energy and charge basis. The length projectors commute
with it, so their products resolve each charge into independent
spin ladders.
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


variable {w : Magnet N}

theorem C_slice (f : w.Frame) (hq : w.Q = jz N) (j : ℕ) :
    C N j = slice f (site N j) := by
  apply Velocity.on_basis f.B
  intro i
  have hi := f.hq i
  rw [hq] at hi
  rw [C,Axial.profile_eigen _ hi,slice_level]
  split <;> simp

theorem C_star (N j : ℕ) : star (C N j) = C N j :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (Axial.profile_symmetric _ _)

theorem C_idem (N j : ℕ) : C N j*C N j = C N j := by
  rw [C_slice (system 0 0 (0 : Mat N)).frame rfl,slice_sq]

theorem C_charge (N j : ℕ) : jz N * C N j = (site N j : ℂ) • C N j := by
  let f := (system 0 0 (0 : Mat N)).frame
  rw [C_slice f rfl]
  apply Velocity.on_basis f.B
  intro i
  have hi : jz N (f.B i) = (f.charge i : ℂ) • f.B i := f.hq i
  rw [mul_apply_eq_comp,smul_apply,slice_level]
  split
  · next he => rw [hi,he]
  simp

theorem C_raise (N j : ℕ) :
    Spin.plane N 1 * C N j = C N (j+1) * Spin.plane N 1 := by
  let f := (system 0 0 (0 : Mat N)).frame
  rw [C_slice f rfl,C_slice f rfl,site_next]
  exact (slice_raise f _).symm

theorem P_star (N l : ℕ) : star (P N l) = P N l :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (P_hermitian _ _)

theorem P_C (N l j : ℕ) : Commute (P N l) (C N j) :=
  Rotational.commute_profile (P_commute _ (casimir_charge _)) _

theorem P_plane (N l : ℕ) : Commute (P N l) (Spin.plane N 1) :=
  P_commute _ (casimir_raise _ _)

def sector (N j l : ℕ) := C N j * P N l

theorem sector_star (N j l : ℕ) : star (sector N j l) = sector N j l := by
  rw [sector,star_mul,P_star,C_star,(P_C N l j).eq]

theorem sector_idem (N j l : ℕ) :
    sector N j l * sector N j l = sector N j l := by
  rw [sector,←mul_assoc,mul_assoc _ (P N l),(P_C N l j).eq,
    ←mul_assoc,C_idem,mul_assoc,P_idem]

theorem sector_raise (N j l : ℕ) :
    Spin.plane N 1 * sector N j l = sector N (j+1) l * Spin.plane N 1 := by
  rw [sector,sector,←mul_assoc,C_raise,mul_assoc,←(P_plane N l).eq,←mul_assoc]

theorem sector_lower (N j l : ℕ) :
    star (Spin.plane N 1) * sector N (j+1) l = sector N j l * star (Spin.plane N 1) := by
  simpa only [star_mul,sector_star] using congrArg star (sector_raise N j l).symm

theorem charge_sector (N j l : ℕ) :
    jz N * sector N j l = (site N j : ℂ) • sector N j l := by
  rw [sector,←mul_assoc,C_charge,GibbsSymmetry.scalar_mul]

theorem casimir_sector (N j l : ℕ) :
    casimir N * sector N j l = (GraphSpin.value N l : ℂ) • sector N j l := by
  rw [sector,←(P_C N l j).eq,←mul_assoc,casimir_P,GibbsSymmetry.scalar_mul]

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
