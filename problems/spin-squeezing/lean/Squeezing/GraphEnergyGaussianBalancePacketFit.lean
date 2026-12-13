module

public import Squeezing.GraphEnergyGaussianBalancePacketGradient
public import Squeezing.GraphEnergyGaussianBalanceOscillator

@[expose] public section

/-!
# A matrix-valued Gaussian estimate

After subtracting a Gaussian amplitude times a fixed matrix, take the
Hilbert–Schmidt norm of each residual. This reduces the vector estimate
to the scalar inequality anchored at the central charge.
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


def normWeight (N j : ℕ) := 1 + coordinate N j^2

def fitCost (θ : ℝ) :=
  (1+1/θ) + (1+allowance θ*(1+1/θ))/stiffness θ

def sqNorm (X : ℕ → Op N) :=
  ∑ j ∈ range (N+1), normWeight N j * hs (X j)^2

def remainder (θ : ℝ) (X : ℕ → Op N) (Y : Op N) (j : ℕ) :=
  X j - (gaussian N θ j:ℂ) • Y

theorem normWeight_pos (N j : ℕ) : 0 < normWeight N j :=
  add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)

theorem sqNorm_nonneg (X : ℕ → Op N) : 0 ≤ sqNorm X :=
  sum_nonneg fun _ _ => mul_nonneg (normWeight_pos _ _).le (sq_nonneg _)

theorem fitCost_pos (ht : 0 < z) : 0 < fitCost z := by
  have hs := stiffness_pos ht
  have ha := allowance_pos ht
  unfold fitCost
  positivity

theorem gaussian_ratio (N : ℕ) (β a : ℝ) (j : ℕ) :
    gaussian N (β*a) j = slope N β a (site N j)*gaussian N (β*a) (j+1) := by
  rw [gaussian,gaussian,amplitude_ratio,mul_div_assoc]

theorem diff_remainder (β a : ℝ) (X : ℕ → Op N) (Y : Op N) (j : ℕ) :
    diff β a (remainder (β*a) X Y) j = diff β a X j := by
  rw [diff,remainder,remainder,gaussian_ratio,Complex.ofReal_mul,
    GibbsSymmetry.scalar_sub,smul_smul,diff]
  abel

theorem gradHS (β a : ℝ) (X : ℕ → Op N) (j : ℕ) :
    gradient N β a (fun i => hs (X i)) j ^ 2 ≤ hs (diff β a X j)^2 := by
  have hh := hs_change (X j) ((slope N β a (site N j):ℂ) • X (j+1))
  have hh' : 0 < slope N β a (site N j) := Real.exp_pos _
  rw [hs_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh'] at hh
  exact sq_le_sq.mpr (hh.trans_eq (abs_of_nonneg hs_nonneg).symm)

theorem hs_zero (N : ℕ) : hs (0 : Op N) = 0 := by
  apply (sq_eq_sq₀ hs_nonneg le_rfl).mp
  rw [hs_basis (EuclideanSpace.basisFun (Exchange.Config N) ℂ)]
  simp

theorem anchored_fit (hn : 0 < N) (ht : 0 < β*a) (X : ℕ → Op N)
    (hz : X (N/2) = 0) :
    sqNorm X ≤ fitCost (β*a)*(N*∑ i ∈ range N, hs (diff β a X i)^2) := by
  let x := fun i => hs (X i)
  let E := ∑ i ∈ range N, hs (diff β a X i)^2
  have hd : ∑ i ∈ range N, gradient N β a x i ^ 2 ≤ E :=
    sum_le_sum fun i _ => gradHS β a X i
  have hu : ∑ i ∈ range (N+1), x i ^2 ≤ (1+1/(β*a))*(N*E) := by
    have he := anchored hn ht x
    have ha : anchor N (β*a) x = 0 := by simp only [anchor,x,hz,hs_zero,zero_div]
    simp only [ha,zero_mul,sub_zero] at he
    apply (he.trans (mul_le_mul_of_nonneg_left hd
      (by unfold pathCost; positivity))).trans_eq
    unfold pathCost
    ring
  have hv := (oscillator hn ht x).trans (add_le_add
    (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left hu (allowance_pos ht).le))
  change (∑ i ∈ range (N+1), (1+coordinate N i^2)*x i^2) ≤ fitCost (β*a)*(N*E)
  simp only [add_mul (1:ℝ),one_mul,sum_add_distrib]
  rw [fitCost,add_mul]
  refine add_le_add hu ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ (stiffness_pos ht),mul_comm _ (stiffness _)]
  exact hv.trans_eq (by ring)

theorem fit (hn : 0 < N) (ht : 0 < β*a) (X : ℕ → Op N) :
    ∃ Y : Op N, sqNorm (remainder (β*a) X Y) ≤
      fitCost (β*a)*(N*∑ i ∈ range N, hs (diff β a X i)^2) := by
  let Y := ((gaussian N (β*a) (N/2):ℂ)⁻¹) • X (N/2)
  have hz : remainder (β*a) X Y (N/2) = 0 := by
    have hp := Complex.ofReal_ne_zero.mpr (gaussian_pos N (β*a) (N/2)).ne'
    rw [remainder,show (gaussian N (β*a) (N/2):ℂ) • Y = X (N/2) by
      unfold Y; rw [smul_smul,mul_inv_cancel₀ hp,one_coeff],sub_self]
  refine ⟨Y,?_⟩
  simpa only [diff_remainder] using anchored_fit hn ht _ hz

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
