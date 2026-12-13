module

public import Squeezing.GraphCostAngular
public import Squeezing.GraphCostBridge

@[expose] public section

/-!
# Exactly which observation times give scalable squeezing
-/

noncomputable section
namespace Squeezing.GraphCost
open ChainOperators Conjecture Mixed MixedNoise OAT CubicTime PairNoise
open Filter
open scoped Topology

variable {n : ℕ → ℕ} {ρ : ∀ k, Op (n k + 2)} {t s R : ℕ → ℝ} {a κ C : ℝ}

namespace Sequence

variable (h : Sequence ρ s R κ)
include h

/-- A perturbation can dominate the ideal variance while leaving the
squeezed variance small. Here we compare both determinants to s². -/
theorem absolute_variance
    (ht : Tendsto (fun k => s k/Real.sqrt (particles (n k))) atTop (𝓝 0))
    (hg : Tendsto (fun k => s k^2) atTop atTop) :
    Tendsto (fun k => spinDet (ρ k)/s k^2) atTop (𝓝 0) := by
  have hd : Tendsto (fun k => determinant (n k) 1 (s k/particles (n k))/
      prediction (n k) (s k) 0) atTop (𝓝 1) := by
    simpa only [one_pow,one_mul,prediction,bending,add_zero] using
      Diffusive.early_determinant h.size ht 1
  refine h.det_limit le_rfl (hg.eventually_gt_atTop 0) ?_ ?_
  · have hh := hd.mul (target_small (n:=n) ht hg)
    rw [mul_zero] at hh
    apply hh.congr'
    filter_upwards with k
    rw [target,div_mul_div_cancel₀ (prediction_pos _ _ (le_refl 0)).ne']
  apply (show Tendsto _ _ _ from h.strength).congr'
  filter_upwards [nonzero hg] with k hk
  rw [Real.sqrt_sq_eq_abs]
  have hh := abs_pos.mpr hk
  have hn := size_pos (n k)
  field_simp

theorem absolute_trial
    (ht : Tendsto (fun k => s k/Real.sqrt (particles (n k))) atTop (𝓝 0))
    (hg : Tendsto (fun k => s k^2) atTop atTop) :
    Tendsto (fun k => trialCost (ρ k)) atTop (𝓝 0) := by
  have hu := (h.absolute_variance ht hg).div (((h.polarized ht).pow 2).mul
    (hg.inv_tendsto_atTop.add ((h.response ht (nonzero hg)).pow 2))) (by norm_num)
  rw [zero_div] at hu
  apply hu.congr'
  filter_upwards [nonzero hg,h.signal ht] with k hk hp
  rw [Pi.div_apply,Pi.inv_apply,trialCost]
  field_simp

theorem cost_of_vanishing (hv : Vanishing ρ) :
    Tendsto (fun k => cost (ρ k)) atTop (𝓝 0) := by
  obtain ⟨hs,ht⟩ := (vanishing_iff h.centered).mp hv
  exact squeeze_zero' ((h.centered.and hs).mono fun _ hk => (hk.1.cost_positive hk.2).le)
    ((h.centered.and hs).mono fun _ hk => (hk.1.cost_bounds hk.2).2) ht

theorem scalable_iff (hb : ∀ᶠ k in atTop, |s k/Real.sqrt (particles (n k))| ≤ C) :
    Vanishing ρ ↔ Tendsto (fun k => s k^2) atTop atTop ∧
      Tendsto (fun k => s k/Real.sqrt (particles (n k))) atTop (𝓝 0) := by
  constructor
  · intro hv
    have hc := h.cost_of_vanishing hv
    exact ⟨h.unbounded hb hc,h.before_collapse hb hc⟩
  rintro ⟨hg,ht⟩
  exact (vanishing_iff h.centered).mpr ⟨h.signal ht,h.absolute_trial ht hg⟩

end Sequence

theorem Family.scalable_iff {σ : ∀ k, ℝ → Op (n k+2)} (h : Family σ a R κ)
    (ht : ∀ᶠ k in atTop, t k ∈ times (n k) C) :
    Vanishing (fun k => σ k (t k)) ↔ Tendsto t atTop atTop ∧
      Tendsto (fun k => t k/Real.sqrt (particles (n k))) atTop (𝓝 0) := by
  rw [(h.sample ht).scalable_iff (window_bound a ht)]
  have ha := h.coupling
  refine ⟨?_,fun ⟨hg,he⟩ => ⟨shear_top ha hg,shear_early a he⟩⟩
  rintro ⟨hg,he⟩
  constructor
  · have hh := (Real.tendsto_sqrt_atTop.comp hg).const_mul_atTop
      (show (0:ℝ) < 2/|a| by positivity)
    apply hh.congr'
    filter_upwards [ht] with k hk
    rw [Function.comp_apply,Real.sqrt_sq_eq_abs,abs_div,abs_mul,abs_of_nonneg hk.1,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    field_simp
  have hh := he.const_mul (2/a)
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards with k
  field_simp

theorem Family.witness_iff {H : ∀ k, Op (n k+2)}
    (h : Family (n:=n) (fun k => quench (H k)) a R κ)
    (ht : ∀ᶠ k in atTop, t k ∈ times (n k) C) :
    (∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 0) ∧ ∀ᶠ k in atTop,
      squeezeWitness (Protection.schrodinger (H k) (t k) (plusX (n k+2))) (q k)) ↔
      Tendsto t atTop atTop ∧
      Tendsto (fun k => t k/Real.sqrt (particles (n k))) atTop (𝓝 0) := by
  rw [←h.scalable_iff ht]
  simp only [Vanishing,witness]

end Squeezing.GraphCost
