module

public import Squeezing.GraphEnergyGaussianCriteria
public import Squeezing.SpectrumFourier

@[expose] public section

/-!
# Moments with forward and reverse transition weights

The matrix entries of a raising observable connect neighboring charge
levels. Consequently a polynomial weight at the initial charge is
bounded by the same degree of polynomial in the final charge.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open RotationSpectrum
variable {N : ℕ} {β m r K a : ℝ} {w : Magnet N} {b : w.Frame}

namespace Criteria

variable (h : Criteria b β a m r K)

theorem r_pos (h : Criteria b β a m r K) : 0 < r := zero_lt_one.trans_le h.large
theorem K_pos (h : Criteria b β a m r K) : 0 < K := zero_lt_one.trans_le h.constant

theorem shift (h : Criteria b β a m r K) (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ i, ∑ j, pair b β i j * f (charge b i)) ≤
      ∑ i, b.prob β i * (f (charge b i) + f (charge b i-step N)) := by
  have he (i j : b.ι) :
      pair b β i j * f (charge b i) = b.prob β i * (b.strength i j * f (charge b i)) +
        b.prob β j * (b.strength i j * f (charge b j-step N)) := by
    unfold pair
    by_cases hs : b.strength i j = 0
    · simp [hs]
    rw [show charge b j - step N = charge b i by
      rw [charge,charge,b.charge_support i j hs]; ring]
    ring
  simp only [he,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j => b.prob β j * (b.strength i j * f (charge b j-step N))),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [←Finset.mul_sum,←Finset.mul_sum,←Finset.sum_mul,←Finset.sum_mul,←mul_add]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_of_le_one_left (hf _) (h.up i))
      (mul_le_of_le_one_left (hf _) (h.down i))) (b.prob_pos _ _).le

theorem pair_growth (h : Criteria b β a m r K) :
    (∑ i, ∑ j, pair b β i j * (1+|charge b i|)^2) ≤ 10*(1+moment b β 2) := by
  apply (h.shift (fun x => (1+|x|)^2) (fun _ => sq_nonneg _)).trans
  have hh (x : ℝ) : (1+|x|)^2 + (1+|x-step N|)^2 ≤ 10*(1+x^2) := by
    have hs : 1+|x-step N| ≤ 2+|x| := by
      have hv := abs_sub x (step N)
      rw [abs_of_pos (step_pos h.size)] at hv
      linarith only [hv,step_le h.size]
    have ha := pow_le_pow_left₀ (by positivity : 0 ≤ 1+|x-step N|) hs 2
    nlinarith only [ha,sq_abs x,sq_nonneg (|x|-1),sq_nonneg x]
  apply (Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hh (charge b i)) (b.prob_pos β i).le).trans
  simp only [mul_left_comm (b.prob β _) 10,←Finset.mul_sum,mul_add,mul_one,
    Finset.sum_add_distrib,←Finset.sum_mul,b.prob_sum,moment,one_mul,le_refl]

theorem pair_fourth (h : Criteria b β a m r K) :
    (∑ i, ∑ j, pair b β i j * charge b i^4) ≤ 17 * K * r^2 := by
  apply (h.shift (fun x => x^4) (fun _ => by positivity)).trans
  have hh (x : ℝ) : x^4 + (x-step N)^4 ≤ 8+9*x^4 := by
    have hs : (x-step N)^2 ≤ 2*(x^2+1) := by
      linarith only [sq_nonneg (x+step N),pow_le_one₀ (step_pos h.size).le
        (step_le h.size) (n:=2)]
    have ha := pow_le_pow_left₀ (sq_nonneg _) hs 2
    linarith only [ha,sq_nonneg (x^2-1)]
  have hx := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hh (charge b i)) (b.prob_pos β i).le
  apply hx.trans
  simp only [mul_add,mul_left_comm (b.prob β _) 9,Finset.sum_add_distrib,
    ←Finset.mul_sum,←Finset.sum_mul,b.prob_sum]
  have hb := h.fourth
  unfold moment at hb
  have ht : 1 ≤ K*r^2 := one_le_mul_of_one_le_of_one_le h.constant (one_le_pow₀ h.large)
  linarith only [ht,hb]

end Criteria

end Squeezing.GraphEnergy.Gaussian
