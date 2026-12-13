module

public import Squeezing.GraphSpinAngleFamily
public import Squeezing.GraphCostAngularPower

@[expose] public section

/-!
# Scalable squeezing throughout the time interval before collapse
-/

noncomputable section
namespace Squeezing.GraphSpin.Angle
open ChainOperators GraphDynamics GraphCost GuardHilbert OAT CubicTime Filter
  Conjecture MixedNoise PairNoise
open scoped Topology

variable {p : Parameters} {a C : ℝ} {n : ℕ → ℕ} {K : ∀ k, Op (n k + 2)}
    {x z : ∀ k, GraphEnergy.Mat (n k + 2)} {t : ℕ → ℝ}

variable (h : Graphs p K x z)
include h

/-- Within a bounded multiple of the square-root time we get
vanishing squeezing precisely when 1 ≪ t ≪ √N. -/
theorem scalable_iff (ha : a ≠ 0) (hE : Small n (errors x z))
    (ht : ∀ᶠ k in atTop, t k ∈ times (n k) C) :
    (∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 0) ∧ ∀ᶠ k in atTop,
      squeezeWitness (Protection.schrodinger (family K p.J a x z k) (t k) (plusX (n k+2))) (q k)) ↔
      Tendsto t atTop atTop ∧
      Tendsto (fun k => t k/Real.sqrt (particles (n k))) atTop (𝓝 0) := by
  obtain ⟨_,_,hs⟩ := protocol h ha hE
  exact hs.witness_iff ht

theorem outer_law (ha : a ≠ 0) (hE : Small n (errors x z)) (ht : Tendsto t atTop atTop)
    (he : Tendsto (fun k => t k/Real.sqrt (particles (n k))) atTop (𝓝 0))
    (ho : Outer n t (errors x z)) :
    Tendsto (fun k => Mixed.cost (quench (family K p.J a x z k) (t k)) /
      target (n k) (a*t k/2) 0) atTop (𝓝 1) := by
  obtain ⟨_,hc,hs⟩ := protocol h ha hE
  exact hs.outer_law hc (Eventually.of_forall fun k => error_nonneg (x k) (z k)) ht he ho

theorem power_law {β b : ℝ} (ha : a ≠ 0) (hβ : 0 < β) (hu : β < 1/2) (hb : 0 < b)
    (ht : Tendsto (fun k => t k/particles (n k)^β) atTop (𝓝 b))
    (hE : Tendsto (fun k => errors x z k/particles (n k)^outerExponent β) atTop (𝓝 0)) :
    Tendsto (fun k => Mixed.cost (quench (family K p.J a x z k) (t k)) /
      target (n k) (a*t k/2) 0) atTop (𝓝 1) := by
  have hh := power_times h.size hβ hu hb ht
  have hs : Small n (errors x z) := by
    have hl := hE.div_atTop ((tendsto_rpow_atTop
      (sub_pos.mpr (outer_range hβ hu).2)).comp (particles_top h.size))
    apply hl.congr'
    filter_upwards with k
    rw [Function.comp_apply,Real.rpow_sub (size_pos _),Real.sqrt_eq_rpow]
    have := size_pos (n k)
    field_simp
  exact outer_law h ha hs hh.1 hh.2 (Outer.power h.size hβ hu hb ht
    (Eventually.of_forall fun k => error_nonneg (x k) (z k)) hE)

end Squeezing.GraphSpin.Angle
