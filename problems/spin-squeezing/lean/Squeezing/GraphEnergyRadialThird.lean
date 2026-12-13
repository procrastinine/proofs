module

public import Squeezing.GraphEnergyRadialFourth

@[expose] public section

/-!
# An extensive absolute third moment from bounded local equations
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open MeanField HybridGibbs Sharp
variable {P : Mat N} {u v c m : ℝ}
  {b : OrthonormalBasis ι ℂ (Space N)} {g : ι → ℝ}

open WeightedTorque

theorem mix_drift_norm (h : Regular P 0) (hv : 0 ≤ v) (hj : v ≤ u)
    {A : Single} (ha : Axis A) (i : Fin N) :
    ‖mixRows P (drift P u v A) i‖ ≤ u := by
  rw [mixRows]
  refine (norm_sum_le _ _).trans (le_trans (b:=∑ j, P i j*u) (Finset.sum_le_sum fun j _ => ?_) ?_)
  · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h.nonneg le_rfl _ _)]
    exact mul_le_mul_of_nonneg_left (drift_norm h hv hj ha j) (h.nonneg le_rfl _ _)
  rw [←Finset.sum_mul,h.rows,one_mul]

theorem curvature_norm (h : Regular P 0) (hv : 0 ≤ v) (hj : v ≤ u)
    {A : Single} (ha : Axis A) (i : Fin N) :
    ‖curvature P u v A i‖ ≤ 2*u := by
  rw [curvature,two_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (field_norm h ha i)).trans (drift_norm h hv hj ha i))
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    ((ha.site_norm i).trans (by norm_num))).trans (mix_drift_norm h hv hj ha i))

theorem iterated_norm (h : Regular P 0) (hv : 0 ≤ v) (hj : v ≤ u) (l : Fin N)
    {w : Space N} (hw : ‖w‖=1) :
    ‖ad (coupling P u v) (ad (coupling P u v) (site Z l)) w‖ ≤ 16*u^2 := by
  have hu := hv.trans hj
  rw [iterated h]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [hw,mul_one,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (curvature_norm h hv hj x_axis l) (curvature_norm h hv hj y_axis l)))
      (show 0 ≤ 4*u by positivity)).trans_eq (by ring)

theorem uncentered_row (he : ∀ i, coupling P u v (b i) = (g i:ℂ) • b i) (i : ι) :
    ∑ j, transition b g i j * (gap g i j)^4 =
      law g (-1) i * ∑ l, ‖ad (coupling P u v) (ad (coupling P u v) (site Z l)) (b i)‖^2 := by
  have hh (l : Fin N) := fourth_site (generator_sym _ _ _) he l i 0
  simp only [sub_zero,Complex.ofReal_zero,zero_smul,←pow_mul] at hh
  simp only [transition,mul_assoc,Finset.sum_mul,←Finset.mul_sum]
  rw [Finset.sum_comm]
  exact congrArg (law g (-1) i * ·) (Finset.sum_congr rfl fun l _ => hh l)

def thirdCost (u : ℝ) := 1/4+(16*u^2)^2

variable [Nonempty ι]

theorem uncentered (h : Regular P 0) (hv : 0 ≤ v) (hj : v ≤ u)
    (he : ∀ i, coupling P u v (b i) = (g i:ℂ) • b i) :
    ∑ i, ∑ j, transition b g i j * (gap g i j)^4 ≤ (16*u^2)^2 * N := by
  simp only [uncentered_row he]
  refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun l _ => pow_le_pow_left₀ (norm_nonneg _)
      (iterated_norm h hv hj l (b.norm_eq_one i)) 2) (law_pos _ _ _).le).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ←Finset.sum_mul,sum_law,one_mul]
  exact (mul_comm _ _).le

theorem third (h : Regular P 0) (hv : 0 ≤ v) (hj : v ≤ u)
    (he : ∀ i, coupling P u v (b i) = (g i:ℂ) • b i) :
    ∑ i, ∑ j, transition b g i j * |gap g i j|^3 ≤ thirdCost u * N := by
  have hh (x : ℝ) : |x|^3 ≤ 1 + x^4 := by
    rcases le_total |x| 1 with hx|hx
    · exact (pow_le_one₀ (abs_nonneg _) hx).trans (le_add_of_nonneg_right (by positivity))
    refine le_add_of_nonneg_of_le zero_le_one ?_
    rw [←Even.pow_abs (by decide : Even 4) x]
    exact pow_le_pow_right₀ hx (by norm_num)
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (hh _) (transition_nn b g i j)).trans ?_
  simp only [mul_add,mul_one,Finset.sum_add_distrib,total_mass,thirdCost]
  linarith only [uncentered h hv hj he]


end Squeezing.GraphEnergy.Radial
