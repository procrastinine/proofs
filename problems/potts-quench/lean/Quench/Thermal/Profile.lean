module

public import Quench.Thermal.Beta

/-!
# The normalized profile and a criterion for its appearance

The limiting response at zero momentum and zero time is one. At all
modes, local uniform convergence to the same profile is equivalent to
a family of equilibrium tests with explicit beta function values.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped ENNReal

namespace Quench.Thermal

variable {x : ℝ}

def value (x κ : ℝ) (m : ℕ) := ‖beta x κ m‖^2 / mass x ^ 2

theorem transform_value (hx : 0 < x) (hx' : x < 1) (κ : ℝ) (m : ℕ) :
    ‖transform (law x) κ m‖^2 = value x κ m := by
  rw [transform_law hx hx',norm_div,div_pow,norm_real,Real.norm_eq_abs,sq_abs,value]

theorem profile_continuous (hx : 0 < x) (hx' : x < 1) : Continuous (profile x) := by
  have _ := law_probability hx hx'
  exact (pair_delay (law_positive x)).continuous

theorem profile_trace (hx : 0 < x) (hx' : x < 1) (κ : ℝ) :
    Trace (fun t => profile x (κ,t)) := by
  have _ := law_probability hx hx'
  exact (pair_delay (law_positive x)).trace κ

theorem profile_harmonic (hx : 0 < x) (hx' : x < 1) (κ : ℝ) (m : ℕ) :
    harmonic (fun t => profile x (κ,t)) m = value x κ m := by
  have _ := law_probability hx hx'
  exact ((pair_delay (law_positive x)).harmonic κ m).trans
    ((pair_harmonic (law_positive x) κ m).trans (transform_value hx hx' κ m))

theorem profile_initial (hx : 0 < x) (hx' : x < 1) (κ : ℝ) :
    profile x (κ,0) = value x κ 0 :=
  profile_harmonic hx hx' κ 0

theorem profile_origin (hx : 0 < x) (hx' : x < 1) : profile x (0,0) = 1 := by
  rw [profile_initial hx hx',value,beta_zero hx hx',norm_real,Real.norm_eq_abs,sq_abs,
    div_self (pow_ne_zero _ (mass_pos hx hx').ne')]

theorem profile_criterion (hx : 0 < x) (hx' : x < 1) (σ : ℕ → ℝ → FiniteMeasure ℝ) :
    (∀ (k : ℕ → ℝ) (κ : ℝ), Tendsto k atTop (𝓝 κ) → ∀ m,
      Tendsto (fun i => coefficient (equilibrium (σ i (k i))) m) atTop
        (𝓝 (value x κ m))) ↔
      LocallyUniform (fun i y => cosine (σ i y.1) y.2) (profile x) := by
  rw [← equilibrium_criterion (profile_continuous hx hx') (profile_trace hx hx')]
  simp only [profile_harmonic hx hx']

end Quench.Thermal
end
