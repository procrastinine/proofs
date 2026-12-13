module

public import Squeezing.GraphEnergyGaussianBalancePacketFit
public import Squeezing.GraphEnergyGaussianBalanceMoment

@[expose] public section

/-!
# Removing the anchor from the matrix estimate

The Gaussian projection on the charge variable has uniformly bounded
norm for the quadratic charge weight. Using it gives the same comparison
matrix for both the left and right spin-length estimates.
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


def average (θ : ℝ) (X : ℕ → Op N) :=
  ∑ j ∈ range (N+1), (gaussian N θ j:ℂ) • X j

def centered (θ : ℝ) (X : ℕ → Op N) := remainder θ X (average θ X)

def projectionCost (θ : ℝ) := 2*(2+momentBound θ 1)

theorem hs_sum {α : Type} (S : Finset α) (X : α → Op N) :
    hs (∑ i ∈ S, X i) ≤ ∑ i ∈ S, hs (X i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty,hs_zero,le_refl]
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact hs_add.trans (add_le_add le_rfl ih)

theorem avg_bound (θ : ℝ) (X : ℕ → Op N) :
    hs (average θ X)^2 ≤ ∑ j ∈ range (N+1), hs (X j)^2 := by
  apply (pow_le_pow_left₀ hs_nonneg (hs_sum _ _) 2).trans
  simp only [hs_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (gaussian_pos N θ _)]
  have hh := sum_mul_sq_le_sq_mul_sq (range (N+1)) (gaussian N θ) (fun j => hs (X j))
  rwa [gaussian_unit,one_mul] at hh

theorem avg_weight (θ : ℝ) (X : ℕ → Op N) : hs (average θ X)^2 ≤ sqNorm X := by
  apply (avg_bound θ X).trans
  exact sum_le_sum fun i _ => le_mul_of_one_le_left (sq_nonneg _)
    (le_add_of_nonneg_right (sq_nonneg _))

theorem avg_sub (θ : ℝ) (X : ℕ → Op N) (Y : Op N) :
    average θ (remainder θ X Y) = average θ X-Y := by
  simp only [average,remainder,GibbsSymmetry.scalar_sub,smul_smul,sum_sub_distrib]
  congr 1
  simp only [←sq,←sum_smul,←Complex.ofReal_pow,←Complex.ofReal_sum,gaussian_unit,
    Complex.ofReal_one,one_coeff]

theorem avg_left (θ : ℝ) (X : ℕ → Op N) (T : Op N) :
    average θ (fun j => T * X j) = T * average θ X := by
  simp only [average,mul_sum,GibbsSymmetry.mul_scalar]

theorem avg_star (θ : ℝ) (X : ℕ → Op N) :
    average θ (fun j => star (X j)) = star (average θ X) := by
  simp only [average,op_star_sum,star_const,Complex.star_def,Complex.conj_ofReal]

theorem center_left (θ : ℝ) (X : ℕ → Op N) (T : Op N) (j : ℕ) :
    centered θ (fun i => T * X i) j = T * centered θ X j := by
  rw [centered,remainder,avg_left,centered,remainder,mul_sub,GibbsSymmetry.mul_scalar]

theorem center_star (θ : ℝ) (X : ℕ → Op N) (j : ℕ) :
    centered θ (fun i => star (X i)) j = star (centered θ X j) := by
  rw [centered,remainder,avg_star,centered,remainder,Ladders.op_star_sub,star_const,
    Complex.star_def,Complex.conj_ofReal]

theorem gaussian_weight (hn : 0 < N) (ht : 0 < z) :
    ∑ i ∈ range (N+1), normWeight N i*gaussian N z i^2 ≤ 1+momentBound z 1 := by
  simp only [normWeight,add_mul,one_mul,sum_add_distrib,gaussian_unit]
  have hh := gaussian_moment hn ht 1
  simp only [probability,pow_one] at hh
  exact add_le_add le_rfl ((sum_congr rfl fun _ _ => mul_comm _ _).le.trans hh)

theorem projection_bound (hn : 0 < N) (ht : 0 < z) (X : ℕ → Op N) (Y : Op N) :
    sqNorm (centered z X) ≤ projectionCost z * sqNorm (remainder z X Y) := by
  let A := remainder z X Y
  have he (i : ℕ) : centered z X i = A i - (gaussian N z i:ℂ) • average z A := by
    unfold A
    rw [avg_sub,remainder,centered,remainder,GibbsSymmetry.scalar_sub]
    abel
  have h₁ (i : ℕ) : normWeight N i * hs (centered z X i)^2 ≤
      2*(normWeight N i * hs (A i)^2 +
        normWeight N i * gaussian N z i^2 * hs (average z A)^2) := by
    rw [he]
    apply (mul_le_mul_of_nonneg_left (hs_sub_square _ _) (normWeight_pos N i).le).trans_eq
    rw [hs_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  apply (sum_le_sum (s:=range (N+1)) fun i _ => h₁ i).trans
  rw [←mul_sum,sum_add_distrib,←sum_mul]
  have h₂ : 0 ≤ 1+momentBound z 1 := (sum_nonneg fun i _ =>
    mul_nonneg (normWeight_pos _ _).le (sq_nonneg _)).trans (gaussian_weight hn ht)
  apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul (gaussian_weight hn ht) (avg_weight z A) (sq_nonneg _) h₂))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  change 2*(sqNorm A+(1+momentBound z 1)*sqNorm A) = projectionCost z*sqNorm A
  rw [projectionCost]
  ring

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
