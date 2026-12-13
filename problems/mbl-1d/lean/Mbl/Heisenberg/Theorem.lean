module

public import Mbl.Heisenberg.Interpretation.Statement
public import Mbl.Heisenberg.Preparation.Bare
public import Mbl.Heisenberg.Preparation.Strong
public import Mbl.Heisenberg.Rotation.Theorem
public import Mbl.Heisenberg.Thermal.AlmostSure

/-!
# The three conclusions of Theorem 1.1

The estimates from the rotations use two different scales of preparation.
The spin basis gives the rate proportional to log W. For the sharper
exponent one needs an initial reduction at scale log W log log W.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open MeasureTheory Filter Finset
open scoped Topology

open Real (log exp)

/-- Simultaneous bounds in the random-field Heisenberg chain. The
exceptional sets for different temperatures may depend on β. -/
def Bounds (W ζ : ℝ) : Prop :=
  SpreadingBound W ζ ∧ WallControl W ζ ∧ ∀ β : ℝ, MemoryBound W β ζ

variable {W ζ C : ℝ}

theorem HasIntervals.all_temperatures (h : HasIntervals W ζ) (hW : W ≠ 0) :
    Bounds W ζ :=
  ⟨h.bounds.1,h.bounds.2.1,fun β => h.bounds.2.2.2 β (Thermal.cutOverlap_ae hW β)⟩

namespace Rotation

private lemma interval_rate {T : ℝ} (hT : 6 ≤ T) : 3 * exp (-T) < exp (-(T/2)) := by
  have he : 3 < exp (T/2) := by linarith [Real.add_one_le_exp (T/2)]
  refine (mul_lt_mul_of_pos_right he (Real.exp_pos (-T))).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- The spin basis alone gives an initial error of order 1/W. -/
theorem starts_log (hC : 1 ≤ C) (hW : 0 < W) (h : 1 ≤ log W / C) :
    Starts C W (log W / C) := by
  refine ⟨1, log W / C, log W, le_rfl, by simpa, le_rfl, ?_, ?_⟩
  · rw [mul_div_cancel₀ _ (by linarith : C ≠ 0)]
  · intro b hB _
    exact ⟨_, Bare.prepared hB hW (by linarith) le_rfl⟩

theorem Estimate.power (he : Estimate C) (hC : 1 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ W : ℝ in atTop, Bounds W (exp (-c * log W)) := by
  have hC' : 0 < C := by linarith
  refine ⟨1/(2*C),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (6*C))] with W hW h
  have h' : 6 ≤ log W / C := (le_div_iff₀ hC').mpr h
  apply HasIntervals.all_temperatures _ hW.ne'
  refine he.intervals hW (starts_log hC hW (by linarith)) ((interval_rate h').trans_eq ?_)
  congr 1
  ring

/-- An interval estimate at the rate needed for Theorem 1.1.
The large numerical threshold is only a sufficient condition. -/
theorem insulating_intervals (hW : 1 < W) (hL : 1000 ≤ log (log W)) :
    HasIntervals W (exponent (1/262144) W) := by
  obtain ⟨u,r,h⟩ := Start.available_explicit hW hL
  have ht : 6 ≤ Start.coefficient * log W * log (log W) := by
    refine le_trans ?_ h.cells
    have hl := Start.power_le h.rank
    have hd := CoreProblem.degree_large r
    exact_mod_cast (by omega : 6 ≤ Start.length r)
  refine rotation_interval_explicit.intervals (zero_lt_one.trans hW) h.starts
    ((interval_rate ht).trans_eq ?_)
  unfold exponent Start.coefficient
  congr 1
  ring

end Rotation

/-- At a sufficiently large fixed disorder, even the preliminary
choice of the spin basis gives an all-time bound with exponent W⁻ᶜ. -/
theorem heisenberg_power :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ W : ℝ in atTop, Bounds W (exp (-c * log W)) := by
  obtain ⟨C,hC,he⟩ := Rotation.rotation_interval
  exact he.power hC

/-- The three estimates at an explicit exponent, with the wall tail
bounded by exp(−u). The threshold is far from optimized. -/
theorem heisenberg_explicit (hW : 1 < W) (hL : 1000 ≤ log (log W)) :
    Bounds W (exponent (1/262144) W) :=
  (Rotation.insulating_intervals hW hL).all_temperatures (zero_lt_one.trans hW).ne'

theorem Bounds.experiments (h : Bounds W ζ) : Experiment.Conclusions W ζ :=
  ⟨h.1.experiment,h.2.1.experiment,MemoryBound.experiment h.2.2⟩

/-- Theorem 1.1 for the open random-field Heisenberg chain, in the
terms of the independent Mathlib statement. -/
theorem heisenberg_subdiffusion : HeisenbergSubdiffusion := by
  refine ⟨1/262144,by norm_num,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop 1000)] with W hW hL
  exact (heisenberg_explicit hW hL).experiments

end Mbl.Heisenberg
