module

public import Squeezing.GraphEnergyGaussianBalancePacketKernel

@[expose] public section

/-!
# Factoring the error on the shared multiplicity index

The Gaussian coefficient is an orthogonal projection. In particular
the error in the auxiliary marginal factors with one residual on its
left and the original amplitude on its right, at no dimension cost.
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


theorem avg_right (θ : ℝ) (X : ℕ → Op N) (T : Op N) :
    average θ (fun j => X j*T) = average θ X*T := by
  simp only [average,sum_mul,GibbsSymmetry.scalar_mul]

theorem marginal_sub (θ : ℝ) (X : ℕ → Op N) :
    marginal X - average θ X * star (average θ X) =
      ∑ i ∈ range (N+1), centered θ X i * star (X i) := by
  simp only [centered,remainder,sub_mul,sum_sub_distrib,marginal]
  congr 1
  rw [←avg_star,←avg_left,average]
  simp only [GibbsSymmetry.scalar_mul]

theorem test_sub (K : ℕ → ℕ → Op N) (d : ℕ → ℂ) (θ : ℝ) (T U : Op N) :
    read K (product d θ (T-U)) =
      read K (product d θ T)-read K (product d θ U) := by
  simp only [read,product,GibbsSymmetry.scalar_sub,mul_sub,trace_sub,sum_sub_distrib]

theorem test_sum (K : ℕ → ℕ → Op N) (d : ℕ → ℂ) (θ : ℝ) (X : ℕ → Op N) :
    read K (product d θ (∑ l ∈ range (N+1), X l)) =
      ∑ l ∈ range (N+1), read K (product d θ (X l)) := by
  have hs (a : ℂ) : a • (∑ l ∈ range (N+1), X l) = ∑ l ∈ range (N+1), a • X l :=
    Finset.smul_sum
  simp only [read,product,hs,mul_sum,trace_finset]
  rw [sum_comm (f:=fun l i => ∑ j ∈ range (N+1), basisTrace
    (K i j * (((d j * (gaussian N θ j:ℂ)) * star (d i * (gaussian N θ i:ℂ))) • X l)))]
  exact sum_congr rfl fun _ _ => sum_comm

theorem product_cross (d : ℕ → ℂ) (θ : ℝ) (X Y : Op N) :
    product d θ (X*star Y) = pair (dress d (spread θ X)) (dress d (spread θ Y)) := by
  funext i j
  rw [product,pair,dress,dress,spread,spread,smul_smul,smul_smul,star_const,
    GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,smul_smul]

theorem gaussian_mass_pos (ht : 0 < θ) : 0 < 1+momentBound θ 1 := by
  simp only [momentBound]
  positivity

theorem read_cross (hd : Weight N d) (h : Contracts K) (hn : 0 < N)
    (ht : 0 < θ) (X Y : Op N) :
    ‖read K (product d θ (X*star Y))‖ ≤ (1+momentBound θ 1) * (hs X * hs Y) := by
  rw [product_cross]
  apply (read_bound h _ _).trans
  rw [stack_dress hd,stack_dress hd]
  have hh := gaussian_mass_pos ht
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg hh.le (mul_nonneg hs_nonneg hs_nonneg),?_⟩
  apply (mul_le_mul (spread_norm hn ht X) (spread_norm hn ht Y)
    (sqNorm_nonneg _) (mul_nonneg hh.le (sq_nonneg _))).trans_eq
  ring

theorem cross_W (X Y : Op N) :
    X*star Y = X*W N*star (Y*inverseW N) := by
  have hi : star (inverseW N) = inverseW N := scale_star _ _
  rw [star_mul,hi,mul_assoc,←mul_assoc (W N),W_inv,one_mul]

theorem marginal_error_bound (hd : Weight N d) (h : Contracts K) (hn : 0 < N)
    (ht : 0 < θ) (X : ℕ → Op N) :
    ‖read K (product d θ (marginal X)) - read K (sample d (spread θ (average θ X)))‖ ≤
      (1+momentBound θ 1) * Real.sqrt (sqNorm (fun i => centered θ X i*W N) *
        sqNorm (fun i => X i * inverseW N)) := by
  rw [spread_sample,←test_sub,marginal_sub,test_sum]
  apply (norm_sum_le _ _).trans
  have he (i : ℕ) : ‖read K (product d θ (centered θ X i * star (X i)))‖ ≤
      (1+momentBound θ 1)*(hs (centered θ X i * W N)*hs (X i*inverseW N)) := by
    rw [cross_W]
    exact read_cross hd h hn ht _ _
  apply (sum_le_sum (s:=range (N+1)) fun i _ => he i).trans
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (gaussian_mass_pos ht).le
  apply Real.le_sqrt_of_sq_le
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  have hu (T : ℕ → Op N) : ∑ i ∈ range (N+1), hs (T i)^2 ≤ sqNorm T :=
    sum_le_sum fun i _ => le_mul_of_one_le_left (sq_nonneg _)
      (le_add_of_nonneg_right (sq_nonneg _))
  exact mul_le_mul (hu _) (hu _) (by positivity) (sqNorm_nonneg _)

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
