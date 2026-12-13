module

public import Mbl.Sun.AvalancheProcess
public import Mbl.Sun.AvalancheScale

/-!
# Exterior word memory beyond an arbitrary finite bath

The number s of arms can be any positive integer. At shell r the
root mean square coupling bound is g times α to the power r. The
probability of a change anywhere beyond shell R is bounded by the
same random variable at every time and in every finite volume.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun.Avalanche

open Matrix Sequence Mbl.Memory MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology

/-- The geometric prefactor is independent of bath dimension and cut. -/
def prefactor (s : ℕ) (ρ q : ℝ) :=
  16 * Real.sqrt Real.pi * ρ * (s:ℝ)^2 / (1 - Real.sqrt q)^2

lemma prefactor_nonneg (s : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (q : ℝ) : 0 ≤ prefactor s ρ q := by
  unfold prefactor
  positivity

namespace Process.Controls

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Process Ω ι} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : ℕ} {D ρ g α : ℝ}

/-- The cost of one step, uniformly over every Boolean observation. -/
theorem shell_increment (h : P.Controls μ (fun _ => ρ) (strength s g α))
    (hD : (Fintype.card ι : ℝ) ≤ D) (hs : 0 < s) (hg : 0 < g) (ha : 0 < α)
    (hq : ratio s α < 1) (j : ℕ) :
    (∫ x, (P.increment (resolution s D g α) j x)^2 ∂μ) ≤
      8 * Real.sqrt Real.pi * ρ * g * Real.sqrt D * (ratio s α)^(j/s + 1) := by
  have hd : 0 < D := lt_of_lt_of_le (by positivity) hD
  exact (h.increment_mean hD (resolution_pos hd hg ha s) (resolution_decreasing hd hg ha hq) j).trans
    (shell_rate hs hd hg ha (h.density j) j)

/-- A uniform bound for all shell cuts. For s = 1 and s = 2 the
conditions on α are respectively α < 1/√2 and α < 1/2. -/
theorem shells (h : P.Controls μ (fun _ => ρ) (strength s g α))
    (hD : (Fintype.card ι : ℝ) ≤ D) (hs : 0 < s) (hg : 0 < g) (ha : 0 < α)
    (hq : ratio s α < 1) (R : ℕ) :
    (∫ x, P.loss (s*R) x ∂μ) ≤
      prefactor s ρ (ratio s α) * g * Real.sqrt D * (ratio s α)^(R+1) := by
  have hd : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hρ : 0 ≤ ρ := h.density 0
  have hp := (ratio_pos s ha).le
  let K := 8 * Real.sqrt Real.pi * ρ * g * Real.sqrt D
  have hk : 0 ≤ K := by unfold K; positivity
  have hw := resolution_pos hd hg ha s
  have hl := resolution_decreasing hd hg ha hq
  have he (n : ℕ) :
      (∑ j ∈ Finset.Ico (s*R) (n+1),
        Real.sqrt (Path.rate D ρ (strength s g α) (resolution s D g α) j)) ≤
      Real.sqrt K * Real.sqrt (ratio s α) ^ (R+1) * ((s:ℝ) / (1 - Real.sqrt (ratio s α))) :=
    (Finset.sum_le_sum fun j _ => Real.sqrt_le_sqrt
      (shell_rate hs hd hg ha hρ j)).trans (shell_series_tail hs hk hp hq R (n+1))
  refine (h.loss_mean hD hw hl (s*R) he).trans_eq ?_
  rw [tail_constant hk hp]
  unfold K prefactor
  ring

theorem shell_probability (h : P.Controls μ (fun _ => ρ) (strength s g α))
    (hD : (Fintype.card ι : ℝ) ≤ D) (hs : 0 < s) (hg : 0 < g) (ha : 0 < α)
    (hq : ratio s α < 1) (R : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    μ.real {x | δ ≤ P.loss (s*R) x} ≤
      prefactor s ρ (ratio s α) * g * Real.sqrt D * (ratio s α)^(R+1) / δ :=
  (le_div_iff₀' hδ).mpr ((mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun x => (P.loss_mem _ x).1) (h.integrable_loss _) δ).trans
      (h.shells hD hs hg ha hq R))

/-- Almost sure summability of the square roots is stronger than
pointwise convergence, and controls overlap with the field energy. -/
theorem shells_summable (h : P.Controls μ (fun _ => ρ) (strength s g α))
    (hD : (Fintype.card ι : ℝ) ≤ D) (hs : 0 < s) (hg : 0 < g) (ha : 0 < α)
    (hq : ratio s α < 1) :
    ∀ᵐ x ∂μ, Summable (fun R => Real.sqrt (P.loss (s*R) x)) := by
  have hp := (ratio_pos s ha).le
  let K := prefactor s ρ (ratio s α) * g * Real.sqrt D
  have hk : 0 ≤ K := mul_nonneg (mul_nonneg (prefactor_nonneg _ (h.density 0) _) hg.le)
    (Real.sqrt_nonneg _)
  have ht : Real.sqrt (ratio s α) < 1 := by nlinarith [Real.sq_sqrt hp]
  refine summable_sqrt_ae (X := fun R => P.loss (s*R)) (fun _ x => (P.loss_mem _ x).1)
    (fun _ => h.integrable_loss _) (h.shells hD hs hg ha hq) ?_
  refine ((summable_geometric_of_lt_one (Real.sqrt_nonneg _) ht).mul_left
    (Real.sqrt K * Real.sqrt (ratio s α))).congr fun R => ?_
  rw [root_shell hk hp, pow_succ', mul_assoc]

theorem shells_ae (h : P.Controls μ (fun _ => ρ) (strength s g α))
    (hD : (Fintype.card ι : ℝ) ≤ D) (hs : 0 < s) (hg : 0 < g) (ha : 0 < α)
    (hq : ratio s α < 1) :
    ∀ᵐ x ∂μ, Tendsto (fun R => P.loss (s*R) x) atTop (𝓝 0) := by
  filter_upwards [h.shells_summable hD hs hg ha hq] with x hx
  simpa only [Real.sq_sqrt (P.loss_mem _ x).1, zero_pow (by norm_num : (2:ℕ) ≠ 0)] using
    hx.tendsto_atTop_zero.pow 2

end Process.Controls

end Mbl.Sun.Avalanche
