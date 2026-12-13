module

public import Squeezing.GraphEnergyGaussianBalancePacketProjection

@[expose] public section

/-!
# Spin-weighted error of a coherent Gaussian packet

The same coefficient matrix fits every charge on either side of the
density amplitude. The bound uses only the two transport errors and
the fourth moment of charge, with no inverse magnetization factor.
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


def chargeCost (T : Op N) :=
  ∑ j ∈ range (N+1), normWeight N j * ((2+|coordinate N j|)^2 * hs (T*C N j)^2)

def packetCost (w : Magnet N) (β a : ℝ) (T : Op N) :=
  projectionCost (β*a) *
    (2*(fitCost (β*a)*(N*(4*N*energy w β a T +
      2*Real.exp (β*a)*Gaussian.step N^2*hs T^2)) + chargeCost T))

theorem projectionCost_pos (ht : 0 < z) : 0 < projectionCost z := by
  simp only [projectionCost,momentBound]
  positivity

theorem packetCost_star (w : Magnet N) (β a : ℝ) (hc : Commute (jz N) T) :
    packetCost w β a (star T) = packetCost w β a T := by
  have hh (j : ℕ) : hs (star T*C N j) = hs (T*C N j) := by
    rw [←hs_star (A:=star T*C N j),star_mul,C_star,star_star,(C_commute j hc).eq]
  have he : energy w β a (star T) = energy w β a T := by
    rw [energy,energy,star_star,add_comm]
  simp only [packetCost,chargeCost,he,hh,hs_star]

namespace Ladders

variable (s : Ladders N)

theorem remove_gate (hn : 0 < N) (hc : Commute (jz N) T) (θ : ℝ) (Y : Op N) :
    sqNorm (remainder θ (fun j => W N * s.block T j) Y) ≤
      2*(sqNorm (remainder θ (s.filtered T) Y) + chargeCost T) := by
  have h (j : ℕ) : remainder θ (fun i => W N * s.block T i) Y j =
      remainder θ (s.filtered T) Y j + (W N-gateOp N j)*s.block T j := by
    rw [remainder,remainder,filtered,sub_mul]
    abel
  unfold sqNorm chargeCost
  rw [←sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro j _
  rw [h]
  have he := gate_removed hn j (s.block T j)
  rw [s.blockHS _ hc] at he
  apply (mul_le_mul_of_nonneg_left ((hs_add_square _ _).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (by norm_num)))
      (normWeight_pos N j).le).trans_eq
  ring

theorem fit_left (hn : 0 < N) (hβ : 0 < β) (ha : 0 < a)
    (hq : w.Q = jz N) (hA : w.A = Spin.plane N 1) (hc : Commute (jz N) T) :
    sqNorm (fun j => W N * centered (β*a) (s.block T) j) ≤ packetCost w β a T := by
  have ht := mul_pos hβ ha
  obtain ⟨Y,hy⟩ := fit hn ht (s.filtered T)
  have hh := projection_bound hn ht (fun j => W N * s.block T j) Y
  rw [show centered (β*a) (fun j => W N * s.block T j) =
    (fun j => W N * centered (β*a) (s.block T) j) from
      funext (center_left _ (s.block T) _)] at hh
  apply hh.trans
  have he := s.filtered_energy hn hβ ha hq hA hc
  refine mul_le_mul_of_nonneg_left ((s.remove_gate hn hc _ _).trans ?_)
    (projectionCost_pos ht).le
  exact mul_le_mul_of_nonneg_left (add_le_add (hy.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
      (fitCost_pos ht).le)) le_rfl) (by norm_num)

theorem fit_right (hn : 0 < N) (hβ : 0 < β) (ha : 0 < a)
    (hq : w.Q = jz N) (hA : w.A = Spin.plane N 1) (hc : Commute (jz N) T) :
    sqNorm (fun j => centered (β*a) (s.block T) j * W N) ≤ packetCost w β a T := by
  have ht : star (jz N) = jz N :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (Axial.spin_ladder N).symmetric
  have h' : Commute (jz N) (star T) := Commute.star_right (by rw [ht]; exact hc)
  have hh := s.fit_left hn hβ ha hq hA h'
  rw [packetCost_star _ _ _ hc] at hh
  apply le_trans _ hh
  apply le_of_eq
  apply sum_congr rfl
  intro j _
  rw [←hs_star (A:=centered _ _ _ * _),star_mul,W,scale_star,←center_star]
  simp only [s.block_star]

end Ladders

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
