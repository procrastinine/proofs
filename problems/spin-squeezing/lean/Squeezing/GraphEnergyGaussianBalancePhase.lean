module

public import Squeezing.GraphEnergyGaussianBalanceContinuum
public import Squeezing.GraphCostCompact

@[expose] public section

/-!
# Stability of the ordered magnetization

The nonnegative pressure maximizer varies continuously. Every convergent
subsequence of maximizers has the same limit because the pressure is
jointly continuous and its maximizer is unique.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

variable {n : ℕ → ℕ} {P : ∀ k, Mat (n k)} {J Jz β c u m θ D K : ℝ}
  {b U M Θ L R A : ℕ → ℝ}


open Layer.Thermal

theorem pressure_limit_pair (hu : Tendsto U atTop (𝓝 u)) (hm : Tendsto M atTop (𝓝 m)) :
    Tendsto (fun i => pressure (U i) (M i)) atTop (𝓝 (pressure u m)) := by
  have hh := (Real.continuous_cosh.tendsto (u*m)).comp (hu.mul hm)
  have hp := Real.cosh_pos (u*m)
  exact ((hh.const_mul 2).log (by positivity)).sub (hu.mul (hm.pow 2))

theorem phase_limit (hu : Tendsto U atTop (𝓝 u)) (hm : Phase u m)
    (h : ∀ᶠ i in atTop, Phase (U i) (M i)) : Tendsto M atTop (𝓝 m) := by
  have hb : ∀ᶠ i in atTop, |M i| ≤ 1/2 := h.mono fun _ hi =>
    (abs_of_nonneg hi.bounds.1).trans_le hi.bounds.2.le
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  apply GraphCost.compactness hb
  intro φ hφ y hy
  have h' := hφ.eventually h
  have hp : 0 ≤ y := le_of_tendsto_of_tendsto tendsto_const_nhds hy
    (h'.mono fun _ hi => hi.bounds.1)
  have he : pressure u m ≤ pressure u y :=
    le_of_tendsto_of_tendsto (pressure_limit_pair (hu.comp hφ) tendsto_const_nhds)
      (pressure_limit_pair (hu.comp hφ) hy) (h'.mono fun _ hi => hi.maximal hm.bounds.1)
  have hh : y = m := by
    by_contra hn
    exact (hm.strict hp hn).not_ge he
  rw [hh] at hy
  exact Metric.tendsto_nhds.mp hy ε hε

theorem phase_selection (hu : Tendsto U atTop (𝓝 u)) (hr : 2 < u) :
    ∃ m M, Phase u m ∧ 0 < m ∧ Tendsto M atTop (𝓝 m) ∧
      ∀ᶠ i in atTop, Phase (U i) (M i) ∧ 0 < M i := by
  have hh : ∀ x : ℝ, ∃ y, 2 < x → Phase x y ∧ 0 < y := by
    intro x
    by_cases hx : 2 < x
    · obtain ⟨y,hy⟩ := phase_exists ((by norm_num : (0:ℝ) < 2).trans hx)
      exact ⟨y,fun _ => ⟨hy,hy.ordered_iff.mpr hx⟩⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose f hf using hh
  have hp := (hu.eventually_const_lt hr).mono fun i hi => hf (U i) hi
  exact ⟨f u,f ∘ U,(hf u hr).1,(hf u hr).2,phase_limit hu (hf u hr).1
    (hp.mono fun _ hi => hi.1),hp⟩


end Squeezing.GraphEnergy.Gaussian.Balance
