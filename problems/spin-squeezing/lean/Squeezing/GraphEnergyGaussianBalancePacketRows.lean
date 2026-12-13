module

public import Squeezing.GraphEnergyGaussianBalancePacketBlocks

@[expose] public section

/-!
# Coherences between different spin lengths

The raising transition on the common space multiplies each row by a
nonnegative number. Its anticommutator multiplies an entry by the sum
of the row and column factors and therefore controls both separately.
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


theorem rows (T : Op N) : ∑ l ∈ range (N+1), hs (P N l*T)^2 = hs T^2 := by
  rw [←Fin.sum_univ_eq_sum_range]
  exact (graphLength 0 0 (0 : Mat N)).left T

theorem columns (T : Op N) : ∑ l ∈ range (N+1), hs (T*P N l)^2 = hs T^2 := by
  rw [←Fin.sum_univ_eq_sum_range]
  exact (graphLength 0 0 (0 : Mat N)).right T

theorem edge_nonneg (N j l : ℕ) : 0 ≤ edge N j l := by
  unfold edge
  positivity

theorem entry (T : Op N) (j l k : ℕ) :
    P N l*(D N j*T+T*D N j)*P N k =
      ((edge N j l+edge N j k : ℝ):ℂ) • (P N l*T*P N k) := by
  rw [mul_add,add_mul,←mul_assoc (P N l) (D N j),P_D,GibbsSymmetry.scalar_mul,
    GibbsSymmetry.scalar_mul,mul_assoc (P N l) (T*D N j),mul_assoc T,D_P,
    GibbsSymmetry.mul_scalar,GibbsSymmetry.mul_scalar,Complex.ofReal_add,
    coeff_add,mul_assoc (P N l) T (P N k)]

theorem row_bound (T : Op N) (j l : ℕ) :
    edge N j l ^2 * hs (P N l*T)^2 ≤ hs (P N l*(D N j*T+T*D N j))^2 := by
  rw [←columns (P N l*T),←columns (P N l*(D N j*T+T*D N j)),mul_sum]
  apply sum_le_sum
  intro k _
  rw [entry,hs_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (edge_nonneg _ _ _) (edge_nonneg _ _ _)),mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (edge_nonneg _ _ _)
    (le_add_of_nonneg_right (edge_nonneg _ _ _)) _) (sq_nonneg _)

theorem weighted_rows (T : Op N) (j : ℕ) :
    ∑ l ∈ range (N+1), edge N j l ^2 * hs (P N l*T)^2 ≤ hs (D N j*T+T*D N j)^2 := by
  apply (sum_le_sum (s:=range (N+1)) fun l _ => row_bound T j l).trans_eq
  exact rows _

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
