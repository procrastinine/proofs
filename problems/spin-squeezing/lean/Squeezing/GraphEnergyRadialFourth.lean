module

public import Squeezing.GraphEnergyRadialAcceleration

@[expose] public section

/-!
# An explicit fourth-moment estimate for spin transitions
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

variable {w : Space N}

def residual (P : Mat N) (u v : ℝ) (i : Fin N) :=
  ad (coupling P u v) (ad (coupling P u v) (site Z i)) -
    ((4*u:ℝ):ℂ) • (site Z i * energyDensity P u v)

theorem residual_norm (h : Regular P 0) (hn : 0 < N) (hv : 0 ≤ v) (hj : v ≤ u)
    (i : Fin N) (hw : ‖w‖=1) :
    ‖residual P u v i w‖ ≤ 24*u^2 * spread P w i := by
  have hu := hv.trans hj
  rw [residual,iterated h,←GibbsSymmetry.scalar_sub,smul_apply,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (combined_le h hn hv hj i hw)
    (show 0 ≤ 4*u by positivity)).trans_eq (by ring)

theorem residual_sq (h : Regular P 0) (hn : 0 < N) (hv : 0 ≤ v) (hj : v ≤ u) (hw : ‖w‖=1) :
    ∑ i, ‖residual P u v i w‖^2 ≤ 2304*u^4 * (9*energyLoss P w + 1) := by
  refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
    (residual_norm h hn hv hj i hw) 2).trans ?_
  simp only [mul_pow,←Finset.mul_sum]
  have hh := mul_le_mul_of_nonneg_left (spread_square h hn w) (sq_nonneg (24*u^2))
  convert hh using 1 <;> ring

def target (N : ℕ) (u : ℝ) (g : ι → ℝ) (i : ι) := 4*u*g i/N

theorem residual_eigen (he : ∀ i, coupling P u v (b i) = (g i:ℂ) • b i)
    (i : ι) (l : Fin N) :
    residual P u v l (b i) =
      ad (coupling P u v) (ad (coupling P u v) (site Z l)) (b i) -
        (target N u g i:ℂ) • site Z l (b i) := by
  rw [residual,sub_apply,smul_apply,mul_apply_eq_comp,energyDensity,smul_apply,he,
    map_smul,map_smul,smul_smul,smul_smul,target]
  push_cast
  module

theorem fourth_row (he : ∀ i, coupling P u v (b i) = (g i:ℂ) • b i) (i : ι) :
    ∑ j, transition b g i j * (gap g i j ^ 2 - target N u g i)^2 =
      law g (-1) i * ∑ l, ‖residual P u v l (b i)‖^2 := by
  simp only [transition,mul_assoc,Finset.sum_mul,←Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [fourth_site (generator_sym P u v) he,residual_eigen he]

def fourthCost (u v c : ℝ) := 2304*u^4 * (9*allowance u v c + 1)

theorem StaticEstimate.fourth [Nonempty ι] {R : ℝ} (e : StaticEstimate P u v c b g R) :
    ∑ i, ∑ j, transition b g i j * (gap g i j ^ 2 - target N u g i)^2 ≤
      fourthCost u v c * R := by
  have hcopy := e
  obtain ⟨h,hn,hu,hv,hj,he,_,_⟩ := hcopy
  simp only [fourth_row he]
  refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (residual_sq h hn hv hj.le (b.norm_eq_one i)) (law_pos g (-1) i).le).trans ?_
  simp only [mul_left_comm (law g (-1) _) (2304*u^4),←Finset.mul_sum]
  rw [fourthCost,mul_assoc (2304*u^4) _ (R)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [mul_add,mul_one,mul_left_comm (law g (-1) _) 9,
    Finset.sum_add_distrib,←Finset.mul_sum,sum_law]
  linarith only [e.error,e.one]

theorem fourth [Nonempty ι] (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hu : 0 < u) (hv : 0 ≤ v) (hj : v < u) (hm : Phase u m)
    (he : ∀ i, coupling P u v (b i) = (g i:ℂ) • b i) :
    ∑ i, ∑ j, transition b g i j * (gap g i j ^ 2 - target N u g i)^2 ≤
      fourthCost u v c * rate P :=
  (static_estimate h hg hn hc hu hv hj hm he).fourth


end Squeezing.GraphEnergy.Radial
