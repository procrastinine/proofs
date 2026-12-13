module

public import Squeezing.GraphEnergyGaussianBalancePacketSupport

@[expose] public section

/-!
# Charge blocks in the common central space

Compression preserves the Hilbert–Schmidt norm of each invariant
block. In particular one may sum over the charge before or after
identifying all multiplicity spaces.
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


theorem C_commute (j : ℕ) (hc : Commute (jz N) T) : Commute (C N j) T :=
  (Rotational.commute_profile hc.symm _).symm

theorem C_HS (T : Op N) :
    ∑ j ∈ range (N+1), hs (T*C N j)^2 = hs T^2 := by
  let f := (system 0 0 (0 : Mat N)).frame
  simp only [C_slice f rfl,slice_total (spin_lattice f rfl)]

namespace Ladders

variable (s : Ladders N)

theorem leftHS (j : ℕ) (T : Op N) : hs (star (s.U j)*T) = hs (C N j*T) := by
  apply (sq_eq_sq₀ hs_nonneg hs_nonneg).mp
  rw [hs_sq,hs_sq,star_mul,star_mul (C N j) T,star_star,C_star,mul_assoc,
    ←mul_assoc (s.U j),s.onto,mul_assoc,←mul_assoc (C N j),C_idem]

theorem rightHS (j : ℕ) (T : Op N) : hs (T*s.U j) = hs (T*C N j) := by
  rw [←hs_star (A:=T*s.U j),←hs_star (A:=T*C N j),star_mul,star_mul,C_star,s.leftHS]

theorem crossHS (j k : ℕ) (T : Op N) :
    hs (star (s.U k)*T*s.U j) ≤ hs (T*C N j) := by
  rw [mul_assoc,s.leftHS,←s.rightHS j]
  exact hs_mul_left.trans (mul_le_of_le_one_left hs_nonneg (C_norm N k))

theorem blockHS (j : ℕ) (hc : Commute (jz N) T) :
    hs (s.block T j) = hs (T*C N j) := by
  rw [block,mul_assoc,s.leftHS,←mul_assoc,(C_commute j hc).eq,mul_assoc,s.target,s.rightHS]

theorem totalHS (hc : Commute (jz N) T) :
    ∑ j ∈ range (N+1), hs (s.block T j)^2 = hs T^2 := by
  simp only [s.blockHS _ hc,C_HS]

theorem block_star (j : ℕ) (T : Op N) :
    star (s.block T j) = s.block (star T) j := by
  rw [block,block,star_mul,star_mul,star_star,mul_assoc]

theorem block_mul (j : ℕ) (hc : Commute (jz N) T) (A : Op N) :
    s.block (T*A) j = s.block T j * s.block A j := by
  simp only [block,←mul_assoc]
  rw [mul_assoc _ (s.U j) (star (s.U j)),s.onto,
    mul_assoc _ T (C N j),←(C_commute j hc).eq,←mul_assoc,s.target_star]

end Ladders

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
