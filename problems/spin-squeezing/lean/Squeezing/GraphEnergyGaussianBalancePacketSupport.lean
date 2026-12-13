module

public import Squeezing.GraphEnergyGaussianBalancePacketMap

@[expose] public section

/-!
# Source and image of the common-register maps

Each map is a contraction from the central charge into its indicated
charge. All assertions hold for any ladder identification with the
same partial-isometry identities.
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


theorem C_norm (N j : ℕ) : ‖C N j‖ ≤ 1 := by
  have hh := CStarRing.norm_star_mul_self (x:=C N j)
  rw [C_star,C_idem] at hh
  nlinarith

namespace Ladders

variable (s : Ladders N)

theorem U_norm (j : ℕ) : ‖s.U j‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq,←CStarRing.norm_self_mul_star,s.onto,one_pow]
  exact C_norm N j

theorem target (j : ℕ) : C N j*s.U j = s.U j :=
  fixed_left (s.onto j) (C_idem N j)

theorem target_star (j : ℕ) : star (s.U j)*C N j = star (s.U j) := by
  simpa only [star_mul,C_star] using congrArg star (s.target j)

theorem source (j : ℕ) : s.U j*C N (N/2) = s.U j := by
  apply P_ext
  intro l
  rcases le_or_gt |site N j| (spin N l) with h|h
  · have hu : star (s.U j * P N l) * (s.U j * P N l) = sector N (N/2) l := by
      rw [star_mul,P_star,mul_assoc,←mul_assoc (star _),s.initial _ _ h,sector,
        ←mul_assoc,(P_C N l _).eq,mul_assoc,P_idem]
    rw [mul_assoc,←(P_C N l _).eq,←mul_assoc]
    apply fixed_right hu (C_star _ _)
    rw [sector,←mul_assoc,C_idem]
  rw [mul_assoc,←(P_C N l _).eq,←mul_assoc,s.absent j l h,zero_mul]

theorem source_star (j : ℕ) : C N (N/2) * star (s.U j) = star (s.U j) := by
  simpa only [star_mul,C_star] using congrArg star (s.source j)

theorem charge (j : ℕ) : jz N * s.U j = (site N j:ℂ) • s.U j := by
  conv_lhs => rw [←s.target j,←mul_assoc,C_charge,GibbsSymmetry.scalar_mul,s.target]

theorem raise_star (j : ℕ) :
    star (s.U (j+1))*Spin.plane N 1 = D N j * star (s.U j) := by
  simpa only [star_mul,star_star,D_star] using congrArg star (s.lower j)

theorem lower_star (j : ℕ) :
    star (s.U j)*star (Spin.plane N 1) = D N j * star (s.U (j+1)) := by
  simpa only [star_mul,D_star] using congrArg star (s.raise j)

end Ladders

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
