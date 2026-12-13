module

public import Squeezing.GraphEnergyGaussianWeights

@[expose] public section

/-!
# Detailed balance for a linearly growing test function

The charge spectrum has a hard cutoff at order inverse spacing. This
factor cancels the spacing multiplying the squared error of a transition.
For the main part of the transition energy, Young's inequality trades
the third charge moment for the second and fourth moments.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open RotationSpectrum
variable {N : ℕ} {β m r K a : ℝ} {w : Magnet N} {b : w.Frame}

theorem linearize {p q δ v : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hδ : 0 < δ)
    (he : q = p * Real.exp (-(δ*v))) (t : ℝ) :
    |(p-q)/δ - t*p| ≤ (p+q)*(δ*v^2 + |v-t|) := by
  have hh : |(p-q)/δ-v*p| ≤ (p+q)*(δ*v^2) := by
    apply le_of_mul_le_mul_left _ hδ
    rw [←abs_of_pos hδ,←abs_mul,abs_of_pos hδ,mul_sub,mul_div_cancel₀ _ hδ.ne',
      abs_sub_comm,←mul_assoc δ v p]
    linarith only [exp_gap hp hq he]
  apply (abs_sub_le _ (v*p) _).trans
  rw [←sub_mul,abs_mul,abs_of_nonneg hp]
  linarith only [hh,mul_nonneg hq (abs_nonneg (v-t))]

theorem growth_cost {δ ε x : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) (hb : δ*|x| ≤ 1/2)
    (hε : 0 < ε) (he : ε ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ K) (v : ℝ) :
    ε*(δ*v^2 + |v-a*x|)*(1+|x|) ≤ 5*(v-a*x)^2 + K^2*δ^2*x^4 +
      (K^2+1)*ε^2*(1+|x|)^2 := by
  have hl : ε*δ*(1+|x|) ≤ 2 := by
    rw [mul_assoc]
    apply (mul_le_of_le_one_left (by positivity) he).trans
    linarith only [hd,hb]
  have hm : v^2 ≤ 2*(v-a*x)^2 + 2*K^2*x^2 := by
    linarith only [sq_nonneg (v-2*a*x),mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ ha ha' 2) (sq_nonneg x)]
  have hn : ε*δ*(1+|x|)*v^2 ≤
      4*(v-a*x)^2 + K^2*(δ^2*x^4+ε^2*(1+|x|)^2) := by
    apply (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ ε*δ*(1+|x|))).trans
    linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (v-a*x)),
      mul_nonneg (sq_nonneg K) (sq_nonneg (δ*x^2-ε*(1+|x|)))]
  have hs : ε*|v-a*x| *(1+|x|) ≤ (v-a*x)^2 + ε^2*(1+|x|)^2 := by
    linarith only [sq_nonneg (|v-a*x|-ε*(1+|x|)),sq_abs (v-a*x),
      sq_nonneg (v-a*x),sq_nonneg (ε*(1+|x|))]
  linarith only [hn,hs]

namespace Criteria
variable (h : Criteria b β a m r K)

theorem detailed_balance (b : w.Frame) (hn : 0 < N) (β : ℝ) (i j : b.ι) :
    b.prob β j = b.prob β i * Real.exp (-(step N*velocity b β i j)) := by
  rw [b.ratio β j i,velocity,mul_div_cancel₀ _ (step_pos hn).ne',
    ←mul_neg,neg_sub]

def discrepancy (b : w.Frame) (β a : ℝ) (f : ℝ → ℝ) (i j : b.ι) :=
  ((b.prob β i-b.prob β j)/step N - a*charge b i*b.prob β i) *
    b.strength i j * f (charge b i)

theorem individual (h : Criteria b β a m r K) (he : step N*r ≤ 1)
    {f : ℝ → ℝ} (hf : ∀ x, |f x| ≤ 1+|x|) (i j : b.ι) :
    step N*r * |discrepancy b β a f i j| ≤
      5*(pair b β i j*(velocity b β i j-a*charge b i)^2) +
        (K^2*step N^2)*(pair b β i j*charge b i^4) +
        ((K^2+1)*(step N*r)^2)*(pair b β i j*(1+|charge b i|)^2) := by
  have hd := step_pos h.size
  have hr := h.r_pos
  have hs : 0 ≤ b.strength i j := sq_nonneg _
  have ht := linearize (b.prob_pos β i).le (b.prob_pos β j).le hd
    (detailed_balance b h.size β i j) (a*charge b i)
  rw [discrepancy,abs_mul,abs_mul,abs_of_nonneg hs]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_right ht hs) (hf (charge b i))
      (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans ht) hs)) (mul_pos hd hr).le).trans
  have hu := growth_cost hd (step_le h.size) (h.bounded i) (mul_pos hd hr) he
    h.positive h.drift (velocity b β i j)
  have hv := mul_le_mul_of_nonneg_left hu (pair_pos b β i j)
  unfold pair at hv ⊢
  linarith only [hv]
def transitionCost (K : ℝ) := 5*K + 17*K^3 + 10*(K^2+1)

theorem aggregate (h : Criteria b β a m r K) (he : step N*r ≤ 1)
    {f : ℝ → ℝ} (hf : ∀ x, |f x| ≤ 1+|x|) :
    |∑ i, ∑ j, discrepancy b β a f i j| ≤
      transitionCost K * (step N*r) * (1+moment b β 2) := by
  have hd := step_pos h.size
  have hr := h.r_pos
  have hk := h.K_pos
  have hq := moment_nonneg b β
  apply le_of_mul_le_mul_left _ (mul_pos hd hr)
  have ht := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ => h.individual he hf i j
  have hh : |∑ i, ∑ j, discrepancy b β a f i j| ≤
      ∑ i, ∑ j, |discrepancy b β a f i j| :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
  apply (mul_le_mul_of_nonneg_left hh (mul_pos hd hr).le).trans
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at ht
  apply ht.trans
  have ha := mul_le_mul_of_nonneg_left h.pair_fourth (by positivity : 0 ≤ K^2*step N^2)
  have hb := mul_le_mul_of_nonneg_left h.pair_growth
    (by positivity : 0 ≤ (K^2+1)*(step N*r)^2)
  have hc : 0 ≤ (5*K+17*K^3)*(step N*r)^2*moment b β 2 := by positivity
  have hg := h.gap
  unfold errorGap at hg
  unfold transitionCost
  linarith only [hg,ha,hb,hc]


end Criteria

end Squeezing.GraphEnergy.Gaussian
