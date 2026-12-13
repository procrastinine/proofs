module

public import Squeezing.GraphEnergyGaussianFourier

@[expose] public section

/-!
# Finite charge estimates for a microscopic easy-plane magnet

The small parameter is the pressure cost divided by the square root of
the volume and by the squared ordered length. A lower bound on the latter
in terms of distance from criticality removes any implicit order
parameter from the final estimate.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open RotationSpectrum GraphDynamics DiffuseSpin
variable {N : ℕ} {β m r K a ε J Jz c : ℝ} {w : Magnet N} {b : w.Frame} {P : Mat N}

def responseCost (K a T : ℝ) := (Criteria.price K T + T^2) * (2*(a+1)/a)

def centerCost (K a : ℝ) := responseCost K a 0 / a
def varianceCost (K a : ℝ) := responseCost K a 1 / a
def fourierCost (K a t : ℝ) := 2*|t/a| * responseCost K a |t|

structure Estimates (H Q : Op N) (β a K ε : ℝ) : Prop where
  center : |step N * gibbs H Q β| ≤ centerCost K a * ε
  variance : |gibbs H (Q^2) β / N - 1/a| ≤ varianceCost K a * ε
  characteristic : ∀ t, ‖Gaussian.characteristic H Q β t - (Real.exp (-(t^2)/(2*a)):ℂ)‖ ≤
    fourierCost K a t * ε

theorem Criteria.estimates (h : Criteria b β a m r K) (hβ : 0 < β) (ha : 0 < a)
    (hm : 0 < m) (hm' : m ≤ 1)
    (hd : step N*r ≤ m^2*ε) (he : ε ≤ 1) (hs : 2*Criteria.price K 1*ε ≤ a) :
    Estimates w.H w.Q β a K ε := by
  have hK := h.K_pos
  have hε : 0 < ε := pos_of_mul_pos_right ((mul_pos (step_pos h.size) h.r_pos).trans_le hd)
    (sq_nonneg m)
  have hp := Criteria.price_pos hK zero_le_one
  have h₁ : m^2 ≤ 1 := pow_le_one₀ hm.le hm'
  have h₂ := hd.trans ((mul_le_of_le_one_left hε.le h₁).trans he)
  have h₃ : 2*Criteria.price K 1*(step N*r) ≤ m^2*a := by
    linarith only [mul_le_mul_of_nonneg_left hd
      (by positivity : 0 ≤ 2*Criteria.price K 1),mul_le_mul_of_nonneg_left hs (sq_nonneg m)]
  have hu := h.absorb hβ hm ha h₂ h₃
  have ht (T : ℝ) (hT : 0 ≤ T) :
      Criteria.price K T*(step N*r)*(1+moment b β 2) ≤ m^2 * (responseCost K a T * ε) := by
    have hq := Criteria.price_pos hK hT
    have hx : 0 ≤ 1+moment b β 2 := add_nonneg zero_le_one (moment_nonneg _ _)
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hd hq.le) hu hx (by positivity)).trans
    unfold responseCost
    linarith only [show 0 ≤ m^2*T^2*(2*(a+1)/a)*ε by positivity]
  constructor
  · have hh := (h.center hβ h₂).trans (ht _ le_rfl)
    rw [abs_mul,abs_of_nonneg (sq_nonneg m),abs_mul,abs_of_pos ha,first] at hh
    rw [centerCost,div_mul_eq_mul_div,le_div_iff₀' ha]
    exact (mul_le_mul_iff_right₀ (pow_pos hm 2)).mp hh
  · have hh := (h.variance hβ h₂).trans (ht _ zero_le_one)
    rw [abs_mul,abs_of_nonneg (sq_nonneg m),second] at hh
    rw [varianceCost,div_mul_eq_mul_div,le_div_iff₀' ha,←abs_of_pos ha,←abs_mul,abs_of_pos ha,
      mul_sub,mul_div_cancel₀ _ ha.ne',abs_sub_comm]
    exact (mul_le_mul_iff_right₀ (pow_pos hm 2)).mp hh
  intro t
  apply (h.fourier hβ hm ha h₂ h₃ t).trans
  have hx := Criteria.budget_nonneg hK (abs_nonneg t) ha m
  apply (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2*|t/a| * Criteria.budget K |t| m a)).trans
  rw [fourierCost,Criteria.budget,show
    2*|t/a| * (Criteria.steinCost K m |t| * (2*(a+1)/a) / m^2) * (m^2 * ε) =
      2*|t/a| * (Criteria.steinCost K m |t| * (2*(a+1)/a)) * ε by field_simp]
  unfold Criteria.steinCost responseCost
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_of_le_one_left (sq_nonneg _) h₁)) (by positivity)) (by positivity)) hε.le

def precision (P : Mat N) (u : ℝ) := u^3 * (step N * rate P) / (u-2)

theorem finite (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) (hu : 2 < β*J/2)
    (he : precision P (β*J/2) ≤ 1)
    (hs : 2*Criteria.price (scaleCost J Jz β c) 1 * precision P (β*J/2) ≤ β*(J-Jz)) :
    Estimates (xxz 0 J Jz P) (jz N) β (β*(J-Jz)) (scaleCost J Jz β c) (precision P (β*J/2)) := by
  obtain ⟨m,hm⟩ := phase_exists ((by norm_num : (0:ℝ) < 2).trans hu)
  let b := (system J Jz P).frame
  have ht := criteria b h hg hn hc hβ hz hj hm
  refine ht.estimates hβ (mul_pos hβ (sub_pos.mpr hj)) (hm.ordered_iff.mpr hu)
    (by linarith only [hm.bounds.2]) ?_ he hs
  have hx := (phase_size hm le_rfl).2
  rw [max_eq_right (sub_nonneg.mpr hu.le)] at hx
  rw [precision,←mul_div_assoc,le_div_iff₀ (sub_pos.mpr hu)]
  linarith only [mul_le_mul_of_nonneg_left hx (mul_nonneg (step_pos hn).le
    (zero_le_one.trans (rate_one hn P)))]

end Squeezing.GraphEnergy.Gaussian
