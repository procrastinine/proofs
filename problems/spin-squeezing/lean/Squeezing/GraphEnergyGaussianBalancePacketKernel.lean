module

public import Squeezing.GraphEnergyGaussianBalancePacketTrace

@[expose] public section

/-!
# The packet density and its comparison product

The scalar factors on each level may include any phase, in particular
the chirp from a quadratic Hamiltonian. Their squared magnitude is
the weight used to test the charge tails.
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

variable {K : ℕ → ℕ → Op N}
variable {d : ℕ → ℂ} {θ : ℝ}


def Weight (N : ℕ) (d : ℕ → ℂ) : Prop := ∀ i, ‖d i‖^2 = normWeight N i

def dress (d : ℕ → ℂ) (X : ℕ → Op N) (i : ℕ) := d i • X i

def spread (θ : ℝ) (T : Op N) (i : ℕ) := (gaussian N θ i:ℂ) • T

def marginal (X : ℕ → Op N) := ∑ i ∈ range (N+1), X i * star (X i)

def sample (d : ℕ → ℂ) (X : ℕ → Op N) := pair (dress d X) (dress d X)

def product (d : ℕ → ℂ) (θ : ℝ) (T : Op N) (i j : ℕ) :=
  ((d i * (gaussian N θ i:ℂ)) * star (d j * (gaussian N θ j:ℂ))) • T

def deviation (K : ℕ → ℕ → Op N) (d : ℕ → ℂ) (θ : ℝ) (X : ℕ → Op N) :=
  ‖read K (sample d X) - read K (product d θ (marginal X))‖

theorem stack_dress (hd : Weight N d) (X : ℕ → Op N) :
    stackNorm (dress d X) = sqNorm X := by
  simp only [stackNorm,dress,hs_smul,mul_pow,hd _,sqNorm]

theorem spread_sample (d : ℕ → ℂ) (θ : ℝ) (T : Op N) :
    sample d (spread θ T) = product d θ (T*star T) := by
  funext i j
  rw [sample,pair,dress,dress,spread,spread,smul_smul,smul_smul,star_const,
    GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,smul_smul,product]

theorem spread_norm (hn : 0 < N) (ht : 0 < θ) (T : Op N) :
    sqNorm (spread θ T) ≤ (1+momentBound θ 1) * hs T^2 := by
  simp only [sqNorm,spread,hs_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,←mul_assoc,←sum_mul]
  exact mul_le_mul_of_nonneg_right (gaussian_weight hn ht) (sq_nonneg _)

theorem read_product (hd : Weight N d) (h : Contracts K) (hn : 0 < N)
    (ht : 0 < θ) (T : Op N) :
    ‖read K (product d θ (T*star T))‖ ≤ (1+momentBound θ 1) * hs T^2 := by
  rw [←spread_sample]
  apply (read_bound h _ _).trans
  rw [←sq,Real.sqrt_sq (stack_nonneg _),stack_dress hd]
  exact spread_norm hn ht _

theorem pair_insert (d : ℕ → ℂ) (X Y : ℕ → Op N) (T U : Op N)
    (h : T*star U=1) :
    pair (dress d X) (dress d Y) =
      pair (dress d (fun j => X j*T)) (dress d (fun j => Y j*U)) := by
  funext i j
  simp only [pair,dress,star_const,star_mul,GibbsSymmetry.scalar_mul,
    GibbsSymmetry.mul_scalar]
  rw [mul_assoc,←mul_assoc T,h,one_mul]

theorem weighted_read (hd : Weight N d) (h : Contracts K) (X Y : ℕ → Op N)
    (T U : Op N) (hu : T*star U=1) :
    ‖read K (pair (dress d X) (dress d Y))‖ ≤
      Real.sqrt (sqNorm (fun j => X j*T) * sqNorm (fun j => Y j*U)) := by
  rw [pair_insert d X Y T U hu]
  apply (read_bound h _ _).trans_eq
  rw [stack_dress hd,stack_dress hd]

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
