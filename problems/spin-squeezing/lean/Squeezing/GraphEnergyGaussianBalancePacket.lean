module

public import Squeezing.GraphEnergyGaussianBalanceSpinLength
public import Squeezing.AxialProfile

@[expose] public section

/-!
# Identifying each charge sector with part of a common space

The central charge, indexed by the floor of half the volume, occurs
on every nonempty spin ladder. A map from this common space to charge
j preserves the spin multiplicity and vanishes on the ladders that do
not reach j. Its consecutive values intertwine the raising operator
with a nonnegative function of spin length.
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


def C (N j : ℕ) := Axial.profile N (fun x => if x = site N j then 1 else 0)

def edge (N j l : ℕ) :=
  Real.sqrt (GraphSpin.value N l-site N j*(site N j+1))/N

def D (N j : ℕ) := ∑ l ∈ range (N+1), (edge N j l : ℂ) • P N l

structure Ladders (N : ℕ) where
  U : ℕ → Op N
  center : U (N/2) = C N (N/2)
  onto (j : ℕ) : U j * star (U j) = C N j
  initial (j l : ℕ) (h : |site N j| ≤ spin N l) :
    star (U j) * U j * P N l = C N (N/2)*P N l
  absent (j l : ℕ) (h : spin N l < |site N j|) : U j * P N l = 0
  commutes (j l : ℕ) : Commute (P N l) (U j)
  raise (j : ℕ) : Spin.plane N 1 * U j = U (j+1)*D N j
  lower (j : ℕ) : star (Spin.plane N 1) * U (j+1) = U j * D N j

def Ladders.block (s : Ladders N) (T : Op N) (j : ℕ) :=
  star (s.U j)*T*s.U j

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
