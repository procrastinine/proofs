module

public import Squeezing.GraphEnergyGaussianBalancePacketDistance

@[expose] public section

/-!
# A packet bound for unit amplitudes

If almost all the mass belongs to long spin ladders, the ordinary
mean square fitting error can be smaller than the bound obtained
with an inverse moment of the spin length. Here we first estimate
every measurement error in terms of that fitting error.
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

def angleCost (θ e : ℝ) :=
  Real.sqrt (e*(2*(e+(1+momentBound θ 1)))) +
    Real.sqrt ((1+momentBound θ 1)*e) + (1+momentBound θ 1)*Real.sqrt e

theorem stack_weight (X : ℕ → Op N) : stackNorm X ≤ sqNorm X :=
  sum_le_sum fun _ _ => le_mul_of_one_le_left (sq_nonneg _)
    (le_add_of_nonneg_right (sq_nonneg _))

theorem avg_unit (hn : 0 < N) (ht : 0 < θ) {X : ℕ → Op N} (hx : stackNorm X = 1) :
    sqNorm (spread θ (average θ X)) ≤ 1+momentBound θ 1 := by
  apply (spread_norm hn ht _).trans
  exact mul_le_of_le_one_right (gaussian_mass_pos ht).le ((avg_bound _ _).trans_eq hx)

theorem decompose (θ : ℝ) (X : ℕ → Op N) :
    sqNorm X ≤ 2*(sqNorm (centered θ X) + sqNorm (spread θ (average θ X))) := by
  unfold sqNorm
  rw [←sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro j _
  have h : hs (X j)^2 ≤ 2*(hs (centered θ X j)^2 + hs (spread θ (average θ X) j)^2) := by
    apply le_trans _ (hs_add_square _ _)
    rw [centered,remainder,spread,sub_add_cancel]
  exact (mul_le_mul_of_nonneg_left h (normWeight_pos N j).le).trans_eq (by ring)

theorem angle_bound (hd : Weight N d) (h : Contracts K) (hn : 0 < N) (ht : 0 < θ)
    {X : ℕ → Op N} (hx : stackNorm X = 1) {e : ℝ} (he : sqNorm (centered θ X) ≤ e) :
    deviation K d θ X ≤ angleCost θ e := by
  have hh := gaussian_mass_pos ht
  have he₀ := (sqNorm_nonneg _).trans he
  have hb := avg_unit hn ht hx
  have hu := (decompose θ X).trans (mul_le_mul_of_nonneg_left (add_le_add he hb)
    (by norm_num : (0:ℝ) ≤ 2))
  unfold deviation angleCost
  apply (norm_sub_le_norm_sub_add_norm_sub _ (read K (sample d (spread θ (average θ X)))) _).trans
  rw [norm_sub_rev (read K (sample d (spread θ (average θ X))))]
  apply add_le_add
  · rw [kernel_sub]
    apply (norm_add_le _ _).trans
    refine add_le_add ((read_bound h _ _).trans ?_) ((read_bound h _ _).trans ?_)
    · rw [stack_dress hd,stack_dress hd]
      exact Real.sqrt_le_sqrt (mul_le_mul he hu (sqNorm_nonneg _) he₀)
    rw [stack_dress hd,stack_dress hd]
    exact Real.sqrt_le_sqrt (mul_le_mul hb he (sqNorm_nonneg _) hh.le)
  rw [spread_sample,←test_sub,marginal_sub,test_sum]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (s:=range (N+1)) fun i _ => read_cross hd h hn ht
    (centered θ X i) (X i)).trans
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ hh.le
  apply Real.le_sqrt_of_sq_le
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  change stackNorm (centered θ X) * stackNorm X ≤ e
  rw [hx,mul_one]
  exact (stack_weight _).trans he

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
