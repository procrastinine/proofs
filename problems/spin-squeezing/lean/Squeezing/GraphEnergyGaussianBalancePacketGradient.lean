module

public import Squeezing.GraphEnergyGaussianBalancePacketLength
public import Squeezing.GraphEnergyGaussianBalancePacketTransport

@[expose] public section

/-!
# A bound on the discrete derivative of the filtered packet

After regularizing the length, the two transport errors and the
lattice spacing control the derivative in Hilbert–Schmidt norm.
This estimate applies to any invariant input amplitude.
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


theorem hs_add_square (X Y : Op N) : hs (X+Y)^2 ≤ 2*(hs X^2+hs Y^2) := by
  apply (pow_le_pow_left₀ hs_nonneg hs_add 2).trans
  linarith only [sq_nonneg (hs X-hs Y)]

theorem hs_sub_square (X Y : Op N) : hs (X-Y)^2 ≤ 2*(hs X^2+hs Y^2) := by
  apply (pow_le_pow_left₀ hs_nonneg hs_sub 2).trans
  linarith only [sq_nonneg (hs X-hs Y)]

def energy (w : Magnet N) (β a : ℝ) (T : Op N) :=
  hs (defect w β a T)^2 + hs (defect w β a (star T))^2

namespace Ladders

variable (s : Ladders N)

def filtered (T : Op N) (j : ℕ) := gateOp N j * s.block T j

theorem filtered_diff (β a : ℝ) (T : Op N) (j : ℕ) :
    diff β a (s.filtered T) j =
      gateOp N j * diff β a (s.block T) j +
        (slope N β a (site N j):ℂ) •
          ((gateOp N j-gateOp N (j+1))*s.block T (j+1)) := by
  rw [diff,filtered,filtered,diff,mul_sub,sub_mul,GibbsSymmetry.mul_scalar,GibbsSymmetry.scalar_sub]
  abel

theorem filtered_point (hn : 0 < N) (hβ : 0 < β) (ha : 0 < a) (T : Op N)
    (hj : j ∈ range N) :
    hs (diff β a (s.filtered T) j)^2 ≤
      4*N*(hs (s.residual β a T j)^2+hs (s.residual β a (star T) j)^2) +
      2*Real.exp (β*a)*Gaussian.step N^2*hs (s.block T (j+1))^2 := by
  have he := gate_energy hn j (diff β a (s.block T) j)
  rw [s.anticommutator] at he
  have hu := hs_add_square (s.residual β a T j) (star (s.residual β a (star T) j))
  rw [hs_star] at hu
  have hh := he.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg N))
  rw [s.filtered_diff]
  apply (hs_add_square _ _).trans
  rw [hs_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  have hg := mul_le_mul (slope_upper hβ ha hj) (gate_change hn j (s.block T (j+1)))
    (sq_nonneg _) (Real.exp_pos _).le
  linarith only [hh,hg]

theorem filtered_energy (hn : 0 < N) (hβ : 0 < β) (ha : 0 < a)
    (hq : w.Q = jz N) (hA : w.A = Spin.plane N 1) (hc : Commute (jz N) T) :
    (∑ j ∈ range N, hs (diff β a (s.filtered T) j)^2) ≤
      4*N*energy w β a T + 2*Real.exp (β*a)*Gaussian.step N^2*hs T^2 := by
  have hb : ∑ j ∈ range N, hs (s.block T (j+1))^2 ≤ hs T^2 := by
    have hh := s.totalHS hc
    rw [sum_range_succ'] at hh
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq hh
  apply (sum_le_sum (s:=range N) fun _ hj => s.filtered_point hn hβ ha T hj).trans
  simp only [sum_add_distrib,←mul_sum,energy]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (s.residual_HS hq hA _ _ _) (s.residual_HS hq hA _ _ _)) (by positivity))
    (mul_le_mul_of_nonneg_left hb (by positivity))

end Ladders

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
