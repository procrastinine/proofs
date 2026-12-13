module

public import Squeezing.GraphEnergyGaussianBalancePacketPhase

@[expose] public section

/-!
# Diagonal weights in a trace test

Testing the weighted packet also permits arbitrary smaller weights.
In particular the same bound applies to the original density matrices
and to the expectation of every physical contraction.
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


def sandwich (r : ℕ → ℂ) (H : ℕ → ℕ → Op N) (i j : ℕ) :=
  (r i * star (r j)) • H i j

def weight (N i : ℕ) := (Real.sqrt (normWeight N i):ℂ)

def discount (N i : ℕ) := (weight N i)⁻¹

theorem discount_le (N i : ℕ) : ‖discount N i‖ ≤ 1 := by
  have he : 1 ≤ normWeight N i := le_add_of_nonneg_right (sq_nonneg _)
  rw [discount,norm_inv,weight,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr he)

theorem sandwich_contracts {r : ℕ → ℂ} (h : ∀ i, ‖r i‖ ≤ 1) (hk : Contracts K) :
    Contracts (sandwich r K) := by
  intro x
  let y := fun j => star (r j) • x j
  have he (i : ℕ) : ∑ j ∈ range (N+1), sandwich r K i j (x j) =
      r i • ∑ j ∈ range (N+1), K i j (y j) := by
    simp only [sandwich,smul_apply,mul_smul,y,map_smul,Finset.smul_sum]
  have hu {a : ℂ} (ha : ‖a‖ ≤ 1) (v : Space N) : ‖a • v‖^2 ≤ ‖v‖^2 := by
    rw [norm_smul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) ha) _
  simp only [he]
  refine le_trans (sum_le_sum fun i _ => hu (h i) _) ((hk y).trans ?_)
  exact sum_le_sum fun i _ => hu (a:=star (r i)) (by rw [norm_star]; exact h i) _

theorem sandwich_read (K H : ℕ → ℕ → Op N) (r : ℕ → ℂ) :
    read K (sandwich r H) = read (sandwich (fun j => star (r j)) K) H := by
  rw [read,read]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sandwich,sandwich,star_star,GibbsSymmetry.mul_scalar,GibbsSymmetry.scalar_mul,
    mul_comm (r j)]

theorem sandwich_sample (d r : ℕ → ℂ) (X : ℕ → Op N) :
    sandwich r (sample d X) = sample (fun i => r i * d i) X := by
  funext i j
  simp only [sandwich,sample,pair,dress,star_const,GibbsSymmetry.scalar_mul,
    GibbsSymmetry.mul_scalar,star_mul,smul_smul]
  congr 1
  ring

theorem sandwich_product (d r : ℕ → ℂ) (θ : ℝ) (A : Op N) :
    sandwich r (product d θ A) = product (fun i => r i * d i) θ A := by
  funext i j
  simp only [sandwich,product,star_mul,smul_smul]
  congr 1
  ring

theorem discount_chirp (N : ℕ) (a t : ℝ) :
    (fun i => discount N i * weightedChirp N a t i) = chirp N a t := by
  funext i
  have he : weight N i ≠ 0 := by
    rw [weight]
    exact_mod_cast (Real.sqrt_pos.mpr (normWeight_pos N i)).ne'
  exact inv_mul_cancel_left₀ he _

theorem discount_deviation (K : ℕ → ℕ → Op N) (a t θ : ℝ) (X : ℕ → Op N) :
    deviation K (chirp N a t) θ X =
      deviation (sandwich (fun i => star (discount N i)) K) (weightedChirp N a t) θ X := by
  rw [deviation,deviation,←sandwich_read,←sandwich_read,sandwich_sample,sandwich_product,
    discount_chirp]

theorem discount_contracts (hk : Contracts K) :
    Contracts (sandwich (fun i => star (discount N i)) K) :=
  sandwich_contracts (fun i => by rw [norm_star]; exact discount_le _ _) hk

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
