module

public import Mbl.Heisenberg.Search
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Uniform integrability of the cost of moving a cut
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open MeasureTheory Finset Filter Mbl.Intervals Mbl.Probability.Front Mbl.Limits.CutScale
open scoped Topology Function

variable {Y : (ℤ → ℝ) → ℕ}

theorem TailBound.moment (h : TailBound Y) :
    Integrable (fun ω => Real.exp ((1/2 : ℝ) * Y ω)) disorder :=
  integrable_exp ((measurable_from_nat (f := fun n : ℕ => (n:ℝ))).comp h.1)
    tailConstant_pos h.2 (by norm_num) (by norm_num)

private def A : ℝ := (1 + tailConstant) * Real.exp 1

private lemma atom (h : TailBound Y) (n : ℕ) :
    (disorder.map Y).real {n} ≤ A * Real.exp (-(n:ℝ)) := by
  by_cases hn : 2 ≤ (n:ℝ)
  · have hm : (disorder.map Y).real {n} = disorder.real {ω | Y ω = n} := by
      rw [measureReal_def, Measure.map_apply h.1 (measurableSet_singleton n)]
      rfl
    rw [hm]
    have hi : {ω | Y ω = n} ⊆ {ω | (n:ℝ)-1 < Y ω} := by
      intro ω hω
      change Y ω = n at hω
      change (n : ℝ) - 1 < Y ω
      rw [hω]
      linarith
    refine ((measureReal_mono hi).trans (h.2 _ (by linarith))).trans ?_
    rw [A, mul_assoc, ← Real.exp_add, show 1 + -(n:ℝ) = -((n:ℝ)-1) by ring]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  · have hn' : (n:ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by
      have : n < 2 := by exact_mod_cast not_le.mp hn
      omega)
    rw [A,mul_assoc,← Real.exp_add]
    exact measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_right tailConstant_pos.le)
      (Real.one_le_exp_iff.mpr (by linarith)))

/-- A uniform bound for the exponential moment, used when averaging
over possible initial sites. -/
theorem TailBound.exp_integral (h : TailBound Y) :
    (∫ ω, Real.exp ((1/2 : ℝ) * Y ω) ∂disorder) ≤
      (1+tailConstant) * Real.exp 1 * (1 - Real.exp (-1/2))⁻¹ := by
  let f (n : ℕ) := Real.exp ((1/2 : ℝ) * n)
  have hm : Measurable f := measurable_from_nat
  have hmf := hm.aestronglyMeasurable (μ := disorder.map Y)
  have hi : Integrable f (disorder.map Y) :=
    (integrable_map_measure hmf h.1.aemeasurable).mpr h.moment
  change (∫ ω, f (Y ω) ∂disorder) ≤ _
  rw [← integral_map h.1.aemeasurable hmf, integral_countable hi]
  have hg := (hasSum_geometric_of_lt_one (Real.exp_pos (-1/2)).le
    (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left A
  refine le_trans ?_ hg.tsum_eq.le
  have hu (n : ℕ) : (disorder.map Y).real {n} • f n ≤ A * Real.exp (-1/2)^n := by
    rw [smul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (atom h n) (show 0 ≤ f n from (Real.exp_pos _).le)).trans_eq ?_
    unfold f
    rw [mul_assoc,← Real.exp_add,← Real.exp_nat_mul]
    congr 2
    ring
  have hs : Summable (fun n : ℕ => (disorder.map Y).real {n} • f n) :=
    Summable.of_nonneg_of_le (fun _ => smul_nonneg measureReal_nonneg (Real.exp_pos _).le) hu hg.summable
  exact hs.tsum_le_tsum hu hg.summable

def cubicBudget : ℝ :=
  6^3 * ((1+tailConstant) * Real.exp 1 * (1 - Real.exp (-1/2))⁻¹)

theorem cubicBudget_pos : 0 < cubicBudget := by
  have := tailConstant_pos
  have : 0 < 1 - Real.exp (-1/2) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  unfold cubicBudget
  positivity

theorem TailBound.cubic (h : TailBound Y) :
    Integrable (fun ω => (1 + (Y ω:ℝ))^3) disorder ∧
    (∫ ω, (1 + (Y ω : ℝ))^3 ∂disorder) ≤ cubicBudget := by
  have hh (ω) : (1 + (Y ω:ℝ))^3 ≤ 6^3 * Real.exp (1/2 * (Y ω:ℝ)) := by
    have hj : 1 + (Y ω:ℝ) ≤ 6 * Real.exp ((Y ω:ℝ)/6) := by
      linarith [Real.add_one_le_exp ((Y ω:ℝ)/6)]
    apply (pow_le_pow_left₀ (by positivity) hj 3).trans_eq
    rw [mul_pow, ← Real.exp_nat_mul, show (↑(3 : ℕ):ℝ) * ((Y ω:ℝ)/6) = 1/2 * Y ω by ring]
  have hi := h.moment.const_mul (6^3)
  have hi' : Integrable (fun ω => (1 + (Y ω : ℝ))^3) disorder := by
    apply hi.mono' (((measurable_from_nat (f := fun n : ℕ => (1+(n:ℝ))^3)).comp h.1).aestronglyMeasurable)
    exact Eventually.of_forall fun ω => (Real.norm_of_nonneg (show 0 ≤ (1 + (Y ω:ℝ))^3 by positivity)).trans_le (hh ω)
  refine ⟨hi', (integral_mono hi' hi hh).trans ?_⟩
  rw [integral_const_mul, cubicBudget]
  exact mul_le_mul_of_nonneg_left h.exp_integral (by positivity)

end Mbl.Heisenberg
