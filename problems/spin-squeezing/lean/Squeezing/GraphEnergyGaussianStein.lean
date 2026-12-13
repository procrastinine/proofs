module

public import Squeezing.GraphEnergyGaussianRecurrence

@[expose] public section

/-!
# A finite-volume Gaussian integration by parts estimate

Both constant and linear functions are admissible along with bounded
smooth functions. In the linear case the error contains the unknown
second moment with a coefficient that vanishes in the scaling limit.
This permits a quantitative estimate by absorption.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open RotationSpectrum
variable {N : ℕ} {β m r K a T : ℝ} {w : Magnet N} {b : w.Frame} {f f' : ℝ → ℝ}

namespace Criteria

def price (K T : ℝ) := transitionCost K + replacementCost K T

theorem price_pos (hK : 0 < K) (hT : 0 ≤ T) : 0 < price K T := by
  unfold price transitionCost replacementCost
  positivity

theorem abs_split (x y : ℝ) : |x| ≤ |y| + |x-y| := by
  have hh := abs_add_le y (x-y)
  rwa [show y+(x-y) = x by ring] at hh

theorem ward (h : Criteria b β a m r K) (hβ : 0 < β) (he : step N*r ≤ 1)
    (hT : 0 ≤ T) (hf : ∀ x, |f x| ≤ 1+|x|) (hd : ∀ x, |diff (step N) f x| ≤ T) :
    |m^2 * (∑ i, b.prob β i * score (step N) a f (charge b i))| ≤
      price K T * (step N*r) * (1+moment b β 2) := by
  have ht := h.aggregate he hf
  rw [h.recurrence hβ] at ht
  have hh := h.replace_score hT hf hd
  rw [abs_sub_comm] at hh
  exact (abs_split _ _).trans ((add_le_add ht hh).trans_eq (by unfold price; ring))

theorem variance (h : Criteria b β a m r K) (hβ : 0 < β) (he : step N*r ≤ 1) :
    |m^2 * (1-a*moment b β 2)| ≤ price K 1 * (step N*r) * (1+moment b β 2) := by
  have hd (x : ℝ) : diff (step N) id x = 1 := by
    rw [diff,id_eq,id_eq,sub_sub_cancel,div_self (step_pos h.size).ne']
  have hh := h.ward hβ he zero_le_one (f:=id)
    (fun x => le_add_of_nonneg_left zero_le_one) (fun x => by rw [hd,abs_one])
  have hs (x : ℝ) : score (step N) a id x = 1-a*x^2 := by rw [score,hd,id_eq]; ring
  simp only [hs,mul_sub,mul_one,mul_left_comm (b.prob β _) a,Finset.sum_sub_distrib,
    ←Finset.mul_sum,b.prob_sum] at hh
  rw [mul_sub,mul_one]
  exact hh

theorem center (h : Criteria b β a m r K) (hβ : 0 < β) (he : step N*r ≤ 1) :
    |m^2 * (a*moment b β 1)| ≤ price K 0 * (step N*r) * (1+moment b β 2) := by
  have hd (x : ℝ) : diff (step N) (fun _ => 1) x = 0 := by rw [diff,sub_self,zero_div]
  have hh := h.ward hβ he le_rfl (f:=fun _ => 1)
    (fun x => by rw [abs_one]; exact le_add_of_nonneg_right (abs_nonneg _))
    (fun x => by rw [hd,abs_zero])
  simp only [score,hd,mul_one,zero_sub,mul_neg,Finset.sum_neg_distrib,abs_neg,
    mul_left_comm (b.prob β _) a,←Finset.mul_sum] at hh
  simpa only [moment,pow_one] using hh

theorem absorb (h : Criteria b β a m r K) (hβ : 0 < β) (hm : 0 < m) (ha : 0 < a)
    (he : step N*r ≤ 1) (hs : 2*price K 1*(step N*r) ≤ m^2*a) :
    1+moment b β 2 ≤ 2*(a+1)/a := by
  have hv := h.variance hβ he
  have ht := mul_le_mul_of_nonneg_right hs (add_nonneg zero_le_one (moment_nonneg b β))
  rw [le_div_iff₀ ha]
  apply le_of_mul_le_mul_left _ (pow_pos hm 2)
  linarith only [(neg_le_abs _).trans hv,ht]

def steinCost (K m T : ℝ) := price K T + m^2*T^2

theorem stein (h : Criteria b β a m r K) (hβ : 0 < β) (he : step N*r ≤ 1)
    (hT : 0 ≤ T) (ht : Test f f' T) :
    |m^2 * ((∑ i, b.prob β i * f' (charge b i)) -
        a*(∑ i, b.prob β i*(charge b i*f (charge b i))))| ≤
      steinCost K m T * (step N*r) * (1+moment b β 2) := by
  have hd := step_pos h.size
  have hw := h.ward hβ he hT (f:=f)
    (fun x => (ht.bounded x).trans (le_add_of_nonneg_right (abs_nonneg _)))
    (fun x => (ht.slope x hd).1)
  let B := ∑ i, b.prob β i * score (step N) a f (charge b i)
  have hh : |B - ((∑ i, b.prob β i * f' (charge b i)) -
      a*(∑ i, b.prob β i*(charge b i*f (charge b i))))| ≤ T^2 * step N := by
    have hx (i : b.ι) : b.prob β i * score (step N) a f (charge b i) =
        b.prob β i * diff (step N) f (charge b i) -
          a*(b.prob β i*(charge b i*f (charge b i))) := by unfold score; ring
    simp only [B,hx,Finset.sum_sub_distrib,←Finset.mul_sum,sub_sub_sub_cancel_right]
    simp only [←Finset.sum_sub_distrib,←mul_sub]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have hq (i : b.ι) : |b.prob β i*(diff (step N) f (charge b i)-f' (charge b i))| ≤
        b.prob β i*(T^2*step N) := by
      rw [abs_mul,abs_of_pos (b.prob_pos _ _)]
      exact mul_le_mul_of_nonneg_left (ht.slope _ hd).2 (b.prob_pos _ _).le
    exact (Finset.sum_le_sum fun i _ => hq i).trans_eq (by rw [←Finset.sum_mul,b.prob_sum,one_mul])
  apply (abs_split _ (m^2*B)).trans
  rw [abs_sub_comm,←mul_sub,abs_mul (m^2) (_-_),abs_of_nonneg (sq_nonneg m)]
  apply (add_le_add hw (mul_le_mul_of_nonneg_left hh (sq_nonneg m))).trans
  have hv : step N ≤ step N*r*(1+moment b β 2) :=
    (le_mul_of_one_le_right hd.le h.large).trans
      (le_mul_of_one_le_right (mul_pos hd h.r_pos).le (le_add_of_nonneg_right (moment_nonneg b β)))
  unfold steinCost
  linarith only [mul_le_mul_of_nonneg_left hv (mul_nonneg (sq_nonneg m) (sq_nonneg T))]

end Criteria

end Squeezing.GraphEnergy.Gaussian
