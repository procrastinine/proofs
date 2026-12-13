module

public import Squeezing.GraphEnergyGaussianBalancePacketFilter

@[expose] public section

/-!
# Functions of the length on the common space

Spin projections give a finite functional calculus on both the original
magnet and the common register. Hilbert–Schmidt norms of left products
are weighted sums of the squared row norms.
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


def scale (N : ℕ) (f : ℕ → ℝ) := ∑ l ∈ range (N+1), (f l:ℂ) • P N l

def W (N : ℕ) := scale N (lengthWeight N)
def inverseW (N : ℕ) := scale N (fun l => (lengthWeight N l)⁻¹)
def gateOp (N j : ℕ) := scale N (gate N j)

theorem scale_P (N : ℕ) (f : ℕ → ℝ) (l : ℕ) :
    scale N f * P N l = (f l:ℂ) • P N l := by
  rw [scale,sum_mul,sum_eq_single l]
  · rw [GibbsSymmetry.scalar_mul,P_idem]
  · intro k _ hk
    rw [GibbsSymmetry.scalar_mul,P_mul hk,coeff_zero]
  intro h
  rw [GraphSpin.P_zero (by have := mt mem_range.mpr h; omega : N < 2*l),mul_zero]

theorem scale_star (N : ℕ) (f : ℕ → ℝ) : star (scale N f) = scale N f := by
  simp only [scale,op_star_sum,star_const,Complex.star_def,Complex.conj_ofReal,P_star]

theorem P_scale (N : ℕ) (f : ℕ → ℝ) (l : ℕ) :
    P N l * scale N f = (f l:ℂ) • P N l := by
  simpa only [star_mul,P_star,scale_star,star_const,Complex.star_def,Complex.conj_ofReal]
    using congrArg star (scale_P N f l)

theorem scale_sub (N : ℕ) (f g : ℕ → ℝ) :
    scale N f-scale N g = scale N (fun l => f l-g l) := by
  apply P_ext
  intro l
  rw [sub_mul,scale_P,scale_P,scale_P,Complex.ofReal_sub,coeff_sub]

theorem lengthWeight_pos (N l : ℕ) : 0 < lengthWeight N l :=
  add_pos_of_pos_of_nonneg one_pos (radius_nonneg N l)

theorem W_inv (N : ℕ) : W N * inverseW N = 1 := by
  apply P_ext
  intro l
  rw [W,inverseW,mul_assoc,scale_P,GibbsSymmetry.mul_scalar,scale_P,smul_smul,
    ←Complex.ofReal_mul,inv_mul_cancel₀ (lengthWeight_pos _ _).ne',Complex.ofReal_one,
    one_coeff,one_mul]

theorem inv_W (N : ℕ) : inverseW N * W N = 1 := by
  simpa only [W,inverseW,star_mul,scale_star,star_one] using congrArg star (W_inv N)

theorem scale_rows (f : ℕ → ℝ) (T : Op N) : hs (scale N f * T)^2 =
    ∑ l ∈ range (N+1), f l^2 * hs (P N l*T)^2 := by
  rw [←rows (scale N f*T)]
  apply sum_congr rfl
  intro l _
  rw [←mul_assoc,P_scale,GibbsSymmetry.scalar_mul,hs_smul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs]

theorem scale_hs (f : ℕ → ℝ) {r : ℝ} (h : ∀ l, |f l| ≤ r) (T : Op N) :
    hs (scale N f*T)^2 ≤ r^2 * hs T^2 := by
  rw [scale_rows,←rows T,mul_sum]
  exact sum_le_sum fun l _ => mul_le_mul_of_nonneg_right
    (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h l) 2) (sq_nonneg _)

theorem gate_energy (hn : 0 < N) (j : ℕ) (T : Op N) :
    hs (gateOp N j*T)^2 ≤ N*hs (D N j*T+T*D N j)^2 := by
  rw [gateOp,scale_rows]
  apply le_trans _ (mul_le_mul_of_nonneg_left (weighted_rows T j) (Nat.cast_nonneg _))
  rw [mul_sum]
  exact sum_le_sum fun l _ => by
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (gate_edge hn j l) (sq_nonneg _)

theorem gate_change (hn : 0 < N) (j : ℕ) (T : Op N) :
    hs ((gateOp N j-gateOp N (j+1))*T)^2 ≤ Gaussian.step N^2 * hs T^2 := by
  rw [gateOp,gateOp,scale_sub]
  exact scale_hs _ (gate_lip hn j) _

theorem gate_removed (hn : 0 < N) (j : ℕ) (T : Op N) :
    hs ((W N-gateOp N j)*T)^2 ≤ (2+|coordinate N j|)^2 * hs T^2 := by
  rw [W,gateOp,scale_sub]
  exact scale_hs _ (gate_gap hn j) _

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
