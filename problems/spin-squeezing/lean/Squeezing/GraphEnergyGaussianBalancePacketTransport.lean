module

public import Squeezing.GraphEnergyGaussianBalancePacketBlocks

@[expose] public section

/-!
# Transporting full charge blocks

The residual of the tilted raising relation controls the sum of
squared errors after identifying all charge spaces. Taking the adjoint
residual as well produces an anticommutator with a positive diagonal
operator, which sees coherences between unequal spin lengths.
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


def defect (w : Magnet N) (β a : ℝ) (T : Op N) := w.A*T-T*w.A*tilt w β a

def diff (β a : ℝ) (X : ℕ → Op N) (j : ℕ) :=
  X j - (slope N β a (site N j):ℂ) • X (j+1)

namespace Ladders

variable (s : Ladders N)

def residual (β a : ℝ) (T : Op N) (j : ℕ) :=
  D N j*s.block T j - (slope N β a (site N j):ℂ) • (s.block T (j+1)*D N j)

theorem tilt_U (hq : w.Q = jz N) (β a : ℝ) (j : ℕ) :
    tilt w β a * s.U j = (slope N β a (site N j):ℂ) • s.U j := by
  have he : tilt w β a * C N j = (slope N β a (site N j):ℂ) • C N j := by
    rw [C_slice w.frame hq,slice_tilt]
  conv_lhs => rw [←s.target j,←mul_assoc,he,GibbsSymmetry.scalar_mul,s.target]

theorem residual_eq (hq : w.Q = jz N) (ha : w.A = Spin.plane N 1)
    (β a : ℝ) (T : Op N) (j : ℕ) :
    s.residual β a T j = star (s.U (j+1))*defect w β a T*s.U j := by
  rw [residual,block,block,defect,ha,mul_sub,sub_mul]
  congr 1
  · simp only [←mul_assoc,s.raise_star]
  simp only [mul_assoc,s.tilt_U hq,s.raise,GibbsSymmetry.mul_scalar]

theorem residual_HS (hq : w.Q = jz N) (ha : w.A = Spin.plane N 1)
    (β a : ℝ) (T : Op N) :
    ∑ j ∈ range N, hs (s.residual β a T j)^2 ≤ hs (defect w β a T)^2 := by
  have hh (j : ℕ) : hs (s.residual β a T j)^2 ≤ hs (defect w β a T*C N j)^2 := by
    rw [s.residual_eq hq ha]
    exact pow_le_pow_left₀ hs_nonneg (s.crossHS _ _ _) 2
  apply (sum_le_sum (s:=range N) fun j _ => hh j).trans
  have he := C_HS (defect w β a T)
  rw [sum_range_succ] at he
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq he

theorem op_star_sub (X Y : Op N) : star (X-Y) = star X-star Y := star_sub X Y

theorem anticommutator (β a : ℝ) (T : Op N) (j : ℕ) :
    let Y := diff β a (s.block T) j
    D N j * Y + Y * D N j = s.residual β a T j + star (s.residual β a (star T) j) := by
  dsimp only [diff,residual]
  rw [op_star_sub,star_mul,star_const,star_mul,D_star,s.block_star,s.block_star,star_star,
    Complex.star_def,Complex.conj_ofReal,mul_sub,sub_mul,GibbsSymmetry.mul_scalar,
    GibbsSymmetry.scalar_mul]
  abel

end Ladders

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
