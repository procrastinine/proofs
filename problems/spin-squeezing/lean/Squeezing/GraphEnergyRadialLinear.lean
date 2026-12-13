module

public import Squeezing.GraphEnergyRadialExpansion

@[expose] public section

/-!
# The normal Stein equation for energy, uniformly in the charge variable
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

def linearError (N : ℕ) (u m : ℝ) (g q : ι → ℝ) (f d : ℝ → ℝ → ℝ) :=
  ∑ i, law g (-1) i * (yCoord N u m (g i) * sample N u m g q f i -
    lengthVariance u m * sample N u m g q d i)

def linearCost (u v m c : ℝ) :=
  (steinCost u v c + expansionCost u * (1+varianceCost u v c)) / gapSlope u m

omit [Fintype ι] in
theorem coord_eq (hn : 0 < N) (u m : ℝ) (g : ι → ℝ) (i : ι) :
    intensive N u g i - m^2 = step N * yCoord N u m (g i) := by
  rw [yCoord,mul_div_cancel₀ _ (step_pos hn).ne']
  rfl

variable [Nonempty ι]

theorem NormalEstimate.linear_remainder {R : ℝ} (e : NormalEstimate P u v m c b g R)
    (hf : Test f d L) (q : ι → ℝ) :
    |discrepancy N u m g q f d - step N*gapSlope u m*linearError N u m g q f d| ≤
      step N^2 * expansionCost u * ((1+varianceCost u v c)*R) * L := by
  have hm := e.phase
  have hn := e.size
  have hs := step_pos hn
  have hu := hm.positive
  have hl := hf.nonneg
  have ht := e.envelope
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht
    (show 0 ≤ step N^2*expansionCost u by unfold expansionCost; positivity)) hl)
  rw [discrepancy,linearError,Finset.mul_sum,←Finset.sum_sub_distrib,
    Finset.mul_sum,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have ha : |sample N u m g q f i| ≤ L := hf.val _ _
  have hb : |sample N u m g q d i| ≤ L := hf.grad _ _
  rw [mul_left_comm (step N * gapSlope u m) (law g (-1) i),←mul_sub,abs_mul,
    abs_of_pos (law_pos g (-1) i),mul_left_comm (step N^2*expansionCost u) (law g (-1) i),
    mul_assoc (law g (-1) i)]
  exact mul_le_mul_of_nonneg_left (linearization hm hs (step_le hn)
    (coord_eq hn u m g i) ha hb) (law_pos _ _ _).le

theorem NormalEstimate.normal {R : ℝ} (e : NormalEstimate P u v m c b g R)
    (hq : ∀ i, jz N (b i) = (q i:ℂ) • b i) (hf : Test f d L) :
    |linearError N u m g q f d| ≤ linearCost u v m c * (step N*R) * L := by
  have hm := e.phase
  have hn := e.size
  have hs := step_pos hn
  have hp := slope_pos hm
  have ha := e.toStaticEstimate.stein (m:=m) hq hf
  rw [div_eq_mul_inv,←Gaussian.step_sq] at ha
  have hb := e.linear_remainder hf q
  apply le_of_mul_le_mul_left _ (mul_pos hs hp)
  rw [←abs_of_pos (mul_pos hs hp),←abs_mul]
  have heq : step N * gapSlope u m * (linearCost u v m c * (step N * R) * L) =
      steinCost u v c * R * L * step N^2 +
        step N^2 * expansionCost u * ((1+varianceCost u v c)*R) * L := by
    rw [linearCost]
    field_simp
  rw [abs_of_pos (mul_pos hs hp),heq,abs_le]
  rw [abs_le] at ha hb
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

theorem normal (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hv : 0 ≤ v) (hj : v < u) (hm : Ordered u m)
    (he : ∀ i, coupling P u v (b i) = (g i:ℂ) • b i)
    (hq : ∀ i, jz N (b i) = (q i:ℂ) • b i) (hf : Test f d L) :
    |linearError N u m g q f d| ≤ linearCost u v m c * (step N*rate P) * L :=
  (normal_estimate h hg hn hc hv hj hm he).normal hq hf


end Squeezing.GraphEnergy.Radial
