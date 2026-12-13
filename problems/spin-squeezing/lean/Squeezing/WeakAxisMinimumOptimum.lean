module

public import Squeezing.WeakAxisMinimumExistence

@[expose] public section

/-!
# The sharp cost and all asymptotically minimizing times

The optimal constants apply to the actual Schrödinger evolution.
Every sequence of times that attains the optimal leading coefficient
has the same limiting rescaled shear.
-/

noncomputable section
namespace Squeezing.WeakAxis
namespace Minimum
open ChainOperators Conjecture Mixed MixedNoise OAT CubicTime PairNoise
  GraphCost Parity GraphSpin.Angle
open Velocity (translate translate_sub translate_smul)
open Filter
open scoped Topology InnerProductSpace

variable {n : ℕ → ℕ} {H : ∀ k, Op (n k+2)} {a δ t z : ℕ → ℝ}
  {κ c b : ℝ}


namespace Protocol
variable (p : Protocol n H a δ)
include p

theorem witness_minimum :
    ∀ᶠ k in atTop, IsLeast {q : ℝ | ∃ τ : ℝ, 0 ≤ τ ∧ a k*τ/2 ≤ horizon (n k) ∧
      squeezeWitness (Protection.schrodinger (H k) τ (plusX (n k+2))) q}
        (optimum (H k) (a k)) := by
  filter_upwards [p.exists_minimizer,p.readout] with k hk hr
  obtain ⟨τ,hτ⟩ := hk
  refine ⟨⟨τ,hτ.1.1,hτ.1.2.1,hτ.attained⟩,?_⟩
  rintro q ⟨u,hu,hl,hw⟩
  have hc := (hr u hu).compare.centered
  have h := (GraphCost.witness _ _ _).mpr hw
  have hm := ((witness_plane_general hc.size hc.y hc.z).mp h).1
  rw [←hτ.eq]
  exact (hτ.2 _ ⟨hu,hl,hm⟩).trans (Homogeneous.Direction.cost_le h)

theorem minimum :
    Tendsto (fun k => scale (n k)^2 * optimum (H k) (a k)) atTop
      (𝓝 (Optimal.minimum 1)) := by
  apply tendsto_order.2
  constructor
  · intro q hq
    obtain ⟨u,hu,hv⟩ := exists_between hq
    filter_upwards [p.exists_minimizer,p.uniform_lower hv] with k hk hb
    obtain ⟨τ,hτ⟩ := hk
    rw [←hτ.eq]
    exact hu.trans_le (hb _ hτ.1)
  intro q hq
  filter_upwards [p.exists_minimizer,p.time_mem (Optimal.angle_pos zero_lt_one),
    p.interval_admissible,p.at_optimum.eventually_lt_const hq] with k hk ht hs hu
  obtain ⟨τ,hτ⟩ := hk
  rw [←hτ.eq]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hτ.2 _ (hs _ ht)) (sq_nonneg _)) hu

theorem sharp_limit :
    Tendsto (fun k => particles (n k)^(2/3:ℝ) * optimum (H k) (a k)) atTop
      (𝓝 ((3:ℝ)^(2/3:ℝ)/2)) := by
  rw [←GraphCost.value]
  apply p.minimum.congr'
  filter_upwards with k
  rw [scale,←Real.rpow_mul_natCast (size_pos _).le]
  norm_num

theorem minimizing_iff (hs : ∀ᶠ k in atTop, admissible (H k) (a k) (t k)) :
    Tendsto (fun k => cost (quench (H k) (t k))/optimum (H k) (a k)) atTop (𝓝 1) ↔
      Tendsto (fun k => (a k*t k/2)/scale (n k)) atTop (𝓝 (Optimal.angle 1)) := by
  have hp := (Optimal.minimum_pos zero_lt_one).ne'
  constructor
  · intro hc
    apply p.optimizer hs
    have hu := p.minimum.mul hc
    rw [mul_one] at hu
    apply hu.congr'
    filter_upwards [p.minimum.eventually_ne hp] with k hk
    rw [mul_assoc,mul_div_cancel₀ _ (right_ne_zero_of_mul hk)]
  intro ht
  have hc := (p.curve (Optimal.angle_pos zero_lt_one) ht).1
  rw [shape_optimum] at hc
  have hh := hc.div p.minimum hp
  rw [div_self hp] at hh
  apply hh.congr'
  filter_upwards with k
  exact mul_div_mul_left _ _ (pow_ne_zero _ (scale_positive _).ne')

theorem exact_time (ht : ∀ᶠ k in atTop, Minimizer (H k) (a k) (t k)) :
    Tendsto (fun k => (a k*t k/2)/scale (n k)) atTop (𝓝 ((3:ℝ)^(1/6:ℝ))) := by
  rw [←GraphCost.peak]
  apply p.optimizer (ht.mono fun _ hk => hk.1)
  exact p.minimum.congr' (ht.mono fun _ hk => congrArg (_ * ·) hk.eq.symm)

theorem uniform_time {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ τ, Minimizer (H k) (a k) τ →
      |(a k*τ/2)/scale (n k)-(3:ℝ)^(1/6:ℝ)| < ε := by
  apply GraphCost.uniform
  intro φ hφ u hu
  have ht := (p.comp hφ).exact_time (t:=u) (Eventually.of_forall hu)
  simpa only [Real.dist_eq,Function.comp_apply] using Metric.tendsto_nhds.mp ht ε hε

end Protocol

end Minimum
end Squeezing.WeakAxis
