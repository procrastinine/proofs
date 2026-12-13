module

public import Squeezing.GraphEnergyTorqueChernoffVolume

@[expose] public section

/-!
# Thermal concentration of local velocities

The constant depends only on the interaction range in number of sites,
the strength incident to each site and the temperature. The variance
scale is the total source strength times its maximum incident strength.
-/

noncomputable section
namespace Squeezing.GraphEnergy.TorqueChernoff
open ChainOperators GuardHilbert HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity Velocity.Pointer Ward GibbsSymmetry
  TowerIdentity QuarticThermal.Distance
open ProductEnergy (logZ logZ_eq)
open DiagonalPressure (deformed deformed_symm)
open scoped InnerProductSpace
open Finset

variable {N k l : ℕ} {H G X D : Op N} {β x R K L J B M c q : ℝ}
variable {V A : ℝ}


def localCost (k : ℕ) (β K : ℝ) :=
  cost β (radiusCost k 1 K) (radiusCost (2*k) (4*k*K) K)

theorem localCost_pos (hk : 0 < k) (hβ : 0 < β) (hK : 0 ≤ K) :
    0 < localCost k β K := by
  unfold localCost cost radiusCost
  positivity

theorem localCost_le (k : ℕ) (hβ : 0 < β) (K : ℝ) :
    localCost k β K ≤ localCost k 1 K * (1/β+β) := by
  unfold localCost cost
  rw [div_one]
  apply le_of_mul_le_mul_right _ hβ
  field_simp
  linarith only [sq_nonneg (radiusCost (2*k) (4*k*K) K),
    sq_nonneg (2*radiusCost k 1 K*β)]

theorem local_bound (h : H.toLinearMap.IsSymmetric) (hx : X.toLinearMap.IsSymmetric)
    (a : Expansion H k K (K*N)) (f : Expansion X k J (J*V))
    (hv : 0 < V) (hβ : 0 < β) (x : ℝ) :
    mgf H (Complex.I • comm H X) β x ≤ Real.exp (localCost k β K*J^2*V*x^2) := by
  let R := Real.sqrt V
  have hr : 0 < R := Real.sqrt_pos.mpr hv
  have he : R^2 = V := Real.sq_sqrt hv.le
  have hj := f.positive
  have hk := a.positive
  have w := fluctuation f hv
  have z := w.velocity a hr
  have hu := nested_bound h hx rfl (nested w a le_rfl hr) (nested z a (by omega) hr)
    hr (radiusCost_nonneg _ (by positivity) hk) (radiusCost_nonneg _ (by positivity) hk) hβ x
  refine hu.trans_eq ?_
  congr 1
  change cost β (radiusCost k (J*R) K) (radiusCost (2*k) (4*k*K*(J*R)) K)*x^2 = _
  rw [←he]
  unfold localCost cost radiusCost
  ring

theorem local_chernoff (h : H.toLinearMap.IsSymmetric) (hx : X.toLinearMap.IsSymmetric)
    (a : Expansion H k K (K*N)) (f : Expansion X k J (J*V))
    (hv : 0 < V) (hβ : 0 < β) (x : ℝ) :
    Real.log (mean (NormedSpace.exp ((-β:ℂ) • H)) (expo (Complex.I • comm H X) (x:ℂ))) ≤
      logZ H β + localCost k β K*J^2*V*x^2 := by
  obtain ⟨b,E,hb⟩ := eigenbasis H h
  rw [log_product h (hermitian h hx)]
  exact add_le_add le_rfl ((Real.log_le_iff_le_exp (mgf_pos hb (hermitian h hx) _ _)).mpr
    (local_bound h hx a f hv hβ x))

theorem local_tail {ι : Type*} [Fintype ι] {b : OrthonormalBasis ι ℂ (Space N)}
    {d : ι → ℝ} {t : ℝ} (h : H.toLinearMap.IsSymmetric) (hx : X.toLinearMap.IsSymmetric)
    (a : Expansion H k K (K*N)) (f : Expansion X k J (J*V))
    (hv : 0 < V) (hβ : 0 < β) (hk : 0 < k) (hj : 0 < J)
    (hd : ∀ i, (Complex.I • comm H X) (b i) = (d i:ℂ) • b i) (ht : 0 ≤ t) :
    gibbs H (tail b d t) β ≤ 2*Real.exp (-(t^2)/(4*(localCost k β K*J^2*V))) := by
  have hc := localCost_pos hk hβ a.positive
  exact tail_of_gaussian h hd (local_bound h hx a f hv hβ) (by positivity) ht


end Squeezing.GraphEnergy.TorqueChernoff
