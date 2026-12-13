module

public import Squeezing.GraphEnergyTorqueChernoffRotation

@[expose] public section

/-!
# Global generating function bounds from local pressure caps

For large sources a linear estimate suffices. For a commutator source
the two small-source restrictions and the linear estimate give one
quadratic constant over the entire real line.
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


def cost (β K L : ℝ) := 2*K^2/β + β*L^2/2

theorem cost_nonneg (hβ : 0 < β) (K L : ℝ) : 0 ≤ cost β K L := by
  unfold cost
  positivity

theorem product_le_cost (hβ : 0 < β) (K L : ℝ) : K*L ≤ cost β K L := by
  rw [cost]
  apply le_of_mul_le_mul_left _ hβ
  rw [mul_add,mul_div_cancel₀ _ hβ.ne']
  linarith only [sq_nonneg (K-β*L),sq_nonneg K]

theorem nested_bound (h : H.toLinearMap.IsSymmetric) (hx : X.toLinearMap.IsSymmetric)
    (he : D = Complex.I • comm H X) (w : Nested X H R K) (z : Nested D H R L)
    (hr : 0 < R) (hk : 0 ≤ K) (hl : 0 ≤ L) (hβ : 0 < β) (x : ℝ) :
    mgf H D β x ≤ Real.exp (cost β K L*x^2) := by
  have hd : D.toLinearMap.IsSymmetric := he.symm ▸ hermitian h hx
  have hv := torque_norm w hr he
  rcases le_total R (L*|x|) with hu|hu
  · exact (large_field h hd hk hv hu β).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (product_le_cost hβ K L) (sq_nonneg _)))
  rcases le_total (β*R) (2*K*|x|) with hs|hs
  · have ht : R ≤ 2*K/β*|x| := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hβ,mul_comm R]
      exact hs
    have he' : K*(2*K/β) ≤ cost β K L := by
      rw [cost,show K*(2*K/β) = 2*K^2/β by ring]
      exact le_add_of_nonneg_right (by positivity)
    exact (large_field h hd hk hv ht β).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right he' (sq_nonneg _)))
  have hp := rotation_cap h hx he w hr hk hβ hs
  apply (pressure_transfer h hd z hr hl hu hp).trans_eq
  rw [abs_of_pos hβ,cost]
  congr 1
  ring

theorem log_product (h : H.toLinearMap.IsSymmetric) (hd : D.toLinearMap.IsSymmetric)
    (β x : ℝ) :
    Real.log (mean (NormedSpace.exp ((-β:ℂ) • H)) (expo D (x:ℂ))) =
      logZ H β + Real.log (mgf H D β x) := by
  obtain ⟨b,E,he⟩ := eigenbasis H h
  rw [product_trace h,Real.log_mul (mgf_pos he hd _ _).ne' (Real.exp_pos _).ne',
    Real.log_exp,add_comm]

theorem nested_chernoff (h : H.toLinearMap.IsSymmetric) (hx : X.toLinearMap.IsSymmetric)
    (he : D = Complex.I • comm H X) (w : Nested X H R K) (z : Nested D H R L)
    (hr : 0 < R) (hk : 0 ≤ K) (hl : 0 ≤ L) (hβ : 0 < β) (x : ℝ) :
    Real.log (mean (NormedSpace.exp ((-β:ℂ) • H)) (expo D (x:ℂ))) ≤
      logZ H β + cost β K L*x^2 := by
  have hd : D.toLinearMap.IsSymmetric := he.symm ▸ hermitian h hx
  obtain ⟨b,E,hb⟩ := eigenbasis H h
  rw [log_product h hd]
  exact add_le_add le_rfl ((Real.log_le_iff_le_exp (mgf_pos hb hd _ _)).mpr
    (nested_bound h hx he w z hr hk hl hβ x))

def sourceCost (β L M J K : ℝ) := max (K+|β| * L^2/2) (M*J)

theorem source_bound (h : H.toLinearMap.IsSymmetric) (hd : D.toLinearMap.IsSymmetric)
    (w : Nested D H R L) (hr : 0 < R) (hl : 0 ≤ L) (hj : L ≤ J)
    (hm : 0 ≤ M) (hn : ‖D‖ ≤ M*R) (hc : 0 ≤ c)
    (hp : ∀ x : ℝ, J*|x| ≤ R → Capped ((-β:ℂ) • H + (x:ℂ) • D)
      (logZ H β+(c+K*x^2))) (x : ℝ) :
    mgf H D β x ≤ Real.exp (c+sourceCost β L M J K*x^2) := by
  rw [sourceCost]
  rcases le_total R (J*|x|) with hx|hx
  · exact (large_field h hd hm hn hx β).trans (Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)).trans
        (le_add_of_nonneg_left hc)))
  have hu := (mul_le_mul_of_nonneg_right hj (abs_nonneg x)).trans hx
  apply (pressure_transfer h hd w hr hl hu (hp x hx)).trans
  rw [Real.exp_le_exp]
  exact (show c+K*x^2+|β| * (L^2*x^2/2) = c+(K+|β| * L^2/2)*x^2 by ring).trans_le
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))


end Squeezing.GraphEnergy.TorqueChernoff
