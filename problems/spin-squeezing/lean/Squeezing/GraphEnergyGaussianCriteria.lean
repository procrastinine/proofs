module

public import Squeezing.GraphEnergyGaussianTorque

@[expose] public section

/-!
# A quantitative spectral criterion for the static Ward identity

The spectral inputs are a fourth charge moment, an error estimate for
the energy gap of a raising transition and a weighted estimate for the
raising intensity. Each is uniform in the choice of joint eigenbasis.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open GraphDynamics Layer.Thermal RotationSpectrum
variable {N : ℕ} {P : Mat N} {J Jz β m c z D r K a : ℝ} {w : Magnet N}

def errorMass (b : w.Frame) (β m : ℝ) :=
  ∑ i, b.prob β i * ((1+charge b i ^ 2)*(row b i-m^2)^2)

def errorGap (b : w.Frame) (β a : ℝ) :=
  ∑ i, ∑ j, pair b β i j * (velocity b β i j-a*charge b i)^2

structure Criteria (b : w.Frame) (β a m r K : ℝ) : Prop where
  size : 0 < N
  large : 1 ≤ r
  constant : 1 ≤ K
  positive : 0 ≤ a
  drift : a ≤ K
  bounded : ∀ i, step N * |charge b i| ≤ 1/2
  up : ∀ i, row b i ≤ 1
  down : ∀ i, col b i ≤ 1
  bracket : ∀ i, col b i-row b i = 2*step N^3*charge b i
  fourth : moment b β 4 ≤ K*r^2
  mass : errorMass b β m ≤ K*(step N * r)^2
  gap : errorGap b β a ≤ K*(step N * r)^2

def massCost (S C : ℝ) := (1+C)*(3*(|S|+4*C)) + C

theorem mass_estimate (b : (system J Jz P).Frame) (hn : 0 < N) (hz : 0 < z)
    (h : ∑ i, b.prob β i * Real.exp (z * charge b i ^ 2) ≤ Real.exp (D*rate P))
    (hm : 0 ≤ m) (hm' : m < 1/2) {S : ℝ}
    (hs : mean (base (xxz 0 J Jz P) β) ((radial N m)^2) ≤ S * rate P) :
    errorMass b β m ≤ massCost S (cost D z) * (step N * rate P)^2 := by
  let C := cost D z
  have hr := rate_one hn P
  have hr' : 0 ≤ rate P := by linarith only [hr]
  have hx : 0 ≤ C := by unfold C cost; positivity
  let M := (∑ i, b.prob β i*(row b i-m^2)^2)
  let B := 3*(|S|+4*C)
  have hb : 0 ≤ B := by unfold B; positivity
  have ht : M ≤ B * step N^2 * rate P := by
    apply (row_mean_sq b hn m β).trans
    have hh := hs.trans (mul_le_mul_of_nonneg_right (le_abs_self S) hr')
    unfold B C
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (step N)),
      mul_le_mul_of_nonneg_left (second_moment b hn hz h) (sq_nonneg (step N))]
  have hf := row_weighted_sq b hn hz h hm hm'
  simp only [errorMass,add_mul,one_mul,mul_add,Finset.sum_add_distrib]
  have hg := mul_le_mul_of_nonneg_left ht (mul_nonneg hx hr')
  have hu := mul_le_mul_of_nonneg_left hr (mul_nonneg (mul_nonneg hb (sq_nonneg (step N))) hr')
  have hv := mul_le_mul_of_nonneg_left (one_le_pow₀ hr (n:=2)) (mul_nonneg hx (sq_nonneg (step N)))
  dsimp only [B,M,C] at ht hg hu hv
  unfold massCost
  linarith only [hf,ht,hg,hu,hv]

def tailCost (J Jz β c : ℝ) :=
  cost (multiplier (β*J/2) (width (β*J/2) c)) (β*(J-Jz)/2)

def scaleCost (J Jz β c : ℝ) :=
  1 + |β*(J-Jz)| + |2*tailCost J Jz β c^2 + tailCost J Jz β c| +
    |massCost (radialCost (β*J/2) (β*Jz/2) c) (tailCost J Jz β c)| +
    |gapCost J Jz β c|

theorem criteria (b : (system J Jz P).Frame) (h : Regular P 0) (hg : Gap P c)
    (hn : 0 < N) (hc : 0 < c) (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J)
    (hm : Phase (β*J/2) m) :
    Criteria b β (β*(J-Jz)) m (rate P) (scaleCost J Jz β c) := by
  have ha := mul_pos hβ (sub_pos.mpr hj)
  have ht := axial_moment b h hg hn hc hβ hz hj hm (half_pos ha).le le_rfl
  have hk (x y z t : ℝ) : let L := 1+|x|+|y|+|z|+|t|
      1 ≤ L ∧ x ≤ L ∧ y ≤ L ∧ z ≤ L ∧ t ≤ L := by
    dsimp only
    refine ⟨?_,?_,?_,?_,?_⟩ <;>
      linarith only [abs_nonneg x,abs_nonneg y,abs_nonneg z,abs_nonneg t,le_abs_self x,
        le_abs_self y,le_abs_self z,le_abs_self t]
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := hk (β*(J-Jz)) (2*tailCost J Jz β c^2 + tailCost J Jz β c)
    (massCost (radialCost (β*J/2) (β*Jz/2) c) (tailCost J Jz β c)) (gapCost J Jz β c)
  refine ⟨hn,rate_one hn P,h₀,ha.le,h₁,charge_size b hn,row_one b hn,col_one b hn,col_row b,
    ?_,?_,?_⟩
  · exact (fourth_moment b hn (half_pos ha) ht).trans
      (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))
  · exact (mass_estimate b hn (half_pos ha) ht hm.bounds.1 hm.bounds.2
      (gibbs_concentration h hg hn hc hβ hz hj hm)).trans
      (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _))
  exact (gap_residual b h hg hn hc hβ hz hj hm).trans
    (mul_le_mul_of_nonneg_right h₄ (sq_nonneg _))

end Squeezing.GraphEnergy.Gaussian
