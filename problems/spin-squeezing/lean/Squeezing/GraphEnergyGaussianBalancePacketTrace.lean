module

public import Squeezing.GraphEnergyGaussianBalancePacketAmplitude

@[expose] public section

/-!
# Duality against an arbitrary test on charge and multiplicities

A test on the direct sum of the charge registers is an operator-valued
matrix. The contraction condition below is the usual operator norm bound
in block coordinates. It allows every off-diagonal charge block.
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


def Contracts (K : ℕ → ℕ → Op N) : Prop :=
  ∀ x : ℕ → Space N,
    (∑ i ∈ range (N+1), ‖∑ j ∈ range (N+1), K i j (x j)‖^2) ≤
      ∑ j ∈ range (N+1), ‖x j‖^2

def read (K H : ℕ → ℕ → Op N) :=
  ∑ i ∈ range (N+1), ∑ j ∈ range (N+1), basisTrace (K i j * H j i)

def pair (X Y : ℕ → Op N) (i j : ℕ) := X i * star (Y j)

def stackNorm (X : ℕ → Op N) := ∑ i ∈ range (N+1), hs (X i)^2

def act (K : ℕ → ℕ → Op N) (X : ℕ → Op N) (i : ℕ) :=
  ∑ j ∈ range (N+1), K i j * X j

theorem trace_finset {α : Type} (S : Finset α) (X : α → Op N) :
    basisTrace (∑ i ∈ S, X i) = ∑ i ∈ S, basisTrace (X i) := by
  let b := EuclideanSpace.basisFun (Exchange.Config N) ℂ
  simp only [Ward.trace_basis _ b,sum_apply,inner_sum]
  rw [sum_comm]

theorem trace_cauchy (X Y : Op N) : ‖basisTrace (X*star Y)‖ ≤ hs X * hs Y := by
  let b := EuclideanSpace.basisFun (Exchange.Config N) ℂ
  rw [cyclic,Ward.trace_basis _ b]
  apply (norm_sum_le _ _).trans
  have he (i : Exchange.Config N) :
      ‖⟪b i,(star Y*X) (b i)⟫_ℂ‖ ≤ ‖X (b i)‖ * ‖Y (b i)‖ := by
    rw [mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right,mul_comm]
    exact norm_inner_le_norm _ _
  apply (sum_le_sum (s:=univ) fun i _ => he i).trans
  apply le_of_sq_le_sq _ (mul_nonneg hs_nonneg hs_nonneg)
  rw [mul_pow,hs_basis b,hs_basis b]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

theorem contractHS (h : Contracts K) (X : ℕ → Op N) :
    stackNorm (act K X) ≤ stackNorm X := by
  let b := EuclideanSpace.basisFun (Exchange.Config N) ℂ
  simp only [stackNorm,hs_basis b,act,sum_apply,mul_apply_eq_comp]
  rw [sum_comm,sum_comm (s:=range (N+1))]
  exact sum_le_sum fun i _ => h (fun j => X j (b i))

theorem read_pair (K : ℕ → ℕ → Op N) (X Y : ℕ → Op N) :
    read K (pair X Y) =
      ∑ i ∈ range (N+1), basisTrace (act K X i * star (Y i)) := by
  simp only [read,pair,act,sum_mul,trace_finset,mul_assoc]

theorem stack_nonneg (X : ℕ → Op N) : 0 ≤ stackNorm X := by
  unfold stackNorm
  positivity

theorem read_bound (h : Contracts K) (X Y : ℕ → Op N) :
    ‖read K (pair X Y)‖ ≤ Real.sqrt (stackNorm X * stackNorm Y) := by
  rw [read_pair]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (s:=range (N+1)) fun i _ => trace_cauchy (act K X i) (Y i)).trans
  apply Real.le_sqrt_of_sq_le
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  exact mul_le_mul_of_nonneg_right (contractHS h X) (stack_nonneg Y)

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
