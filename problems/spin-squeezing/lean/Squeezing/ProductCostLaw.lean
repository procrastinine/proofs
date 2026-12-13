module

public import Squeezing.ProductCostSequence

@[expose] public section

/-!
# Leading squeezing law on every diverging pre-collapse scale

At shear s the two leading terms are 1/(p⁴s²) and s⁴/(6p²N²).
The second term matters even for a noiseless twist of an initially
mixed product. Both the best readout and a specified physical axis
achieve their sum to relative error tending to zero.
-/

noncomputable section
namespace Squeezing.ProductCost

open ChainOperators Mixed MixedNoise OAT CubicTime PairNoise
open GraphCost (nonzero)
open Filter
open scoped Topology

def benchmark (n : ℕ) (p s : ℝ) := (1+Diffusive.cubic n p s)/(p^4*s^2)

variable {p : ℝ}

theorem split (n : ℕ) (hp : 0 < p) {s : ℝ} (hs : s ≠ 0) :
    benchmark n p s = 1/(p^4*s^2) + (s/Real.sqrt (particles n))^4/(6*p^2) := by
  have hn := size_pos n
  rw [benchmark,Diffusive.cubic,div_pow,show Real.sqrt (particles n)^4 = particles n^2 by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt hn.le]]
  field_simp

theorem scaled (n : ℕ) (hp : 0 < p) (s : ℝ) :
    scale n^2 * benchmark n p s = coefficient p (s/scale n) := by
  by_cases hs : s = 0
  · simp [hs,benchmark,coefficient]
  have hn := scale_positive n
  rw [benchmark,Diffusive.cubic,←scale_cube,coefficient]
  field_simp

variable {n : ℕ → ℕ} {ρ : ∀ k, Op (n k+2)} {s R : ℕ → ℝ}

theorem positive (hp : 0 < p) (hg : Tendsto (fun k => s k^2) atTop atTop) :
    ∀ᶠ k in atTop, 0 < benchmark (n k) p (s k) := by
  filter_upwards [nonzero hg] with k hk
  have := Diffusive.cubic_nonneg (n k) p (s k)
  unfold benchmark
  positivity

theorem small (hp : 0 < p) (ht : Tendsto (fun k => s k/Real.sqrt (particles (n k)))
      atTop (𝓝 0)) (hg : Tendsto (fun k => s k^2) atTop atTop) :
    Tendsto (fun k => benchmark (n k) p (s k)) atTop (𝓝 0) := by
  have hh := (hg.inv_tendsto_atTop.div_const (p^4)).add ((ht.pow 4).div_const (6*p^2))
  norm_num at hh
  apply hh.congr'
  filter_upwards [nonzero hg] with k hk
  rw [split _ hp hk]
  ring

namespace Sequence

variable (h : Sequence ρ p s R)
variable (ht : Tendsto (fun k => s k/Real.sqrt (particles (n k))) atTop (𝓝 0))
include h ht

theorem polarized : Tendsto (fun k => magnetization (ρ k)) atTop (𝓝 p) := by
  simpa using h.contrast ht

theorem necessary (hc : Tendsto (fun k => cost (ρ k)) atTop (𝓝 0)) :
    Tendsto (fun k => s k^2) atTop atTop := by
  apply tendsto_atTop.2
  intro C
  have hu := hc.mul (((h.small.const_add |p|).pow 2).const_mul C |>.const_add 2)
  rw [zero_mul] at hu
  filter_upwards [h.finite,h.signal ht,hu.eventually_lt_const zero_lt_one] with k hk hp hl
  by_contra! hs
  exact hl.not_ge ((hk.uncertainty hp).trans (mul_le_mul_of_nonneg_left
    (by rw [mul_pow]; gcongr) (hk.centered.cost_positive hp).le))

theorem variance :
    Tendsto (fun k => spinDet (ρ k)/(1+Diffusive.cubic (n k) p (s k))) atTop (𝓝 1) := by
  have hh := (show Tendsto _ _ _ from h.strength).abs.const_mul ((1+1/p)*3)
  rw [abs_zero,mul_zero] at hh
  apply h.det_limit zero_le_one (Eventually.of_forall fun k =>
    add_pos_of_pos_of_nonneg zero_lt_one (Diffusive.cubic_nonneg (n k) p (s k)))
      (Diffusive.early_determinant h.size ht p)
  apply squeeze_zero' _ _ hh
  · filter_upwards [h.finite] with k hk
    exact div_nonneg ((abs_nonneg _).trans hk.response) (Real.sqrt_nonneg _)
  filter_upwards with k
  rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact perturbation _ h.positive _ _

variable (hg : Tendsto (fun k => s k^2) atTop atTop)
include hg

theorem trial : Tendsto (fun k => trialCost (ρ k)/benchmark (n k) p (s k))
    atTop (𝓝 1) := by
  have hp := h.positive
  have hr := h.response ht (nonzero hg)
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,neg_zero,zero_div,
    Real.exp_zero,mul_one] at hr
  have hd := (((h.polarized ht).pow 2).mul (hg.inv_tendsto_atTop.add
    (hr.pow 2))).div_const (p^4)
  rw [zero_add,←pow_add,show (2:ℕ)+2 = 4 by decide,div_self (by positivity)] at hd
  have hu := (h.variance ht).div hd one_ne_zero
  rw [div_one] at hu
  apply hu.congr'
  filter_upwards [nonzero hg,h.signal ht] with k hk hs
  have := Diffusive.cubic_nonneg (n k) p (s k)
  rw [Pi.div_apply,Pi.inv_apply,trialCost,benchmark]
  field_simp

theorem law :
    Vanishing ρ ∧
    Tendsto (fun k => cost (ρ k)/benchmark (n k) p (s k)) atTop (𝓝 1) ∧
    Tendsto (fun k => trialCost (ρ k)/benchmark (n k) p (s k)) atTop (𝓝 1) := by
  have ht' := h.trial ht hg
  obtain ⟨hv,hc⟩ := cost_of_trial h.centered (h.signal ht) (ProductCost.positive h.positive hg)
    (ProductCost.small h.positive ht hg) ht'
  exact ⟨(vanishing_iff h.centered).mpr ⟨h.signal ht,hv⟩,hc,ht'⟩

end Sequence
end Squeezing.ProductCost
