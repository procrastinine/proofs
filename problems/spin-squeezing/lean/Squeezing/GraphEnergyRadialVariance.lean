module

public import Squeezing.GraphEnergyRadialRadius

@[expose] public section

/-!
# Concentration of the rescaled energy under the graph Gibbs law
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open Gaussian (step step_pos step_normal step_le)
open MeanField Sharp
variable {P : Mat N} {u v c m L : ℝ}
  {b : OrthonormalBasis ι ℂ (Space N)} {g q : ι → ℝ} {f d : ℝ → ℝ → ℝ}

open HybridGibbs Mixed MixedNoise Velocity.Pointer
open Gaussian (radial radial_symm radialCost)
open Layer.Thermal (pressure Ordered)

private theorem switch_square {a z e : ℝ} (hn : 0 < N)
    (ha : |a| ≤ N) (he : |a-z| ≤ e) :
    (step N*a)^2 ≤ (step N*z)^2 + 2*e := by
  have hh := mul_le_mul ha he (abs_nonneg _) (Nat.cast_nonneg _)
  rw [←abs_mul] at hh
  have hp := (le_abs_self _).trans hh
  have hb : a^2 ≤ z^2 + 2*(N:ℝ)*e := by
    linarith only [hp,sq_nonneg (a-z)]
  rw [mul_pow,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg (step N)),
    congrArg (· * e) (step_normal hn)]

theorem point_variance (h : Regular P 0) (hn : 0 < N) (hu : 0 < u) (hv : 0 ≤ v)
    (hj : v ≤ u) (hm : Phase u m)
    (he : ∀ i, coupling P u v (b i) = (g i:ℂ) • b i) (i : ι) :
    (yCoord N u m (g i))^2 ≤ expval ((radial N m)^2) (b i) + 2*energyLoss P (b i) := by
  refine le_trans ?_ (add_le_add_left (radial_jensen (b.norm_eq_one i) m) _)
  rw [point_eq hn,←level_expval _ _ _ (b.norm_eq_one i) (he i),radial_eval hn (b.norm_eq_one i)]
  apply switch_square hn (score_size h hu hv hj hm (b.norm_eq_one i))
  rw [sub_sub_sub_cancel_right]
  exact radius_loss h hn hu hv hj (b i)

def varianceCost (u v c : ℝ) := radialCost u v c + 2*allowance u v c

structure NormalEstimate (P : Mat N) (u v m c : ℝ)
    (b : OrthonormalBasis ι ℂ (Space N)) (g : ι → ℝ) (R : ℝ) : Prop
    extends StaticEstimate P u v c b g R where
  phase : Ordered u m
  envelope : ∑ i, law g (-1) i * (1+(yCoord N u m (g i))^2) ≤ (1+varianceCost u v c)*R

variable [Nonempty ι]

theorem spin_variance (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hv : 0 ≤ v) (hj : v ≤ u) (hm : Phase u m)
    (he : ∀ i, coupling P u v (b i) = (g i:ℂ) • b i) :
    ∑ i, law g (-1) i * expval ((radial N m)^2) (b i) ≤ radialCost u v c * rate P := by
  have hs := generator_sym P u v
  rw [←Velocity.gibbs_basis he,←base_mean hs]
  refine Gaussian.concentration h hg hn hc hm hv hj (Thermal.gibbs_density hs (-1)) ?_
  rw [Thermal.gibbs_entropy hs he,base_mean hs]
  have hh := (Real.le_log_iff_exp_le (partition_pos _ _)).mpr (partition_floor h hm he)
  linarith only [hh]

theorem variance (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hu : 0 < u) (hv : 0 ≤ v) (hj : v < u) (hm : Phase u m)
    (he : ∀ i, coupling P u v (b i) = (g i:ℂ) • b i) :
    ∑ i, law g (-1) i * (yCoord N u m (g i))^2 ≤ varianceCost u v c * rate P := by
  refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (point_variance h hn hu hv hj.le hm he i) (law_pos g (-1) i).le).trans ?_
  simp only [mul_add,mul_left_comm (law g (-1) _) 2,Finset.sum_add_distrib,
    ←Finset.mul_sum,varianceCost]
  linarith only [spin_variance h hg hn hc hv hj.le hm he,static_bound h hg hn hc hu hv hj hm he]

theorem envelope_mean (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hu : 0 < u) (hv : 0 ≤ v) (hj : v < u) (hm : Phase u m)
    (he : ∀ i, coupling P u v (b i) = (g i:ℂ) • b i) :
    ∑ i, law g (-1) i * (1+(yCoord N u m (g i))^2) ≤
      (1+varianceCost u v c) * rate P := by
  simp only [mul_add,mul_one,Finset.sum_add_distrib,sum_law]
  linarith only [variance h hg hn hc hu hv hj hm he,rate_one hn P]

theorem normal_estimate (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hv : 0 ≤ v) (hj : v < u) (hm : Ordered u m)
    (he : ∀ i, coupling P u v (b i) = (g i:ℂ) • b i) :
    NormalEstimate P u v m c b g (rate P) :=
  ⟨static_estimate h hg hn hc hm.positive hv hj (Or.inl hm) he,hm,
    envelope_mean h hg hn hc hm.positive hv hj (Or.inl hm) he⟩


end Squeezing.GraphEnergy.Radial
