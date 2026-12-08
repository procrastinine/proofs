import Kpz.LaxChain.Floor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Measures used in the scalar transport counterexample -/

noncomputable section

open MeasureTheory Set Filter Topology
open intervalIntegral
open scoped ENNReal Interval

namespace Kpz.Transport.Scalar

/-- Reflection symmetrizes a measure on the positive half-axis. -/
def symm (μ : Measure ℝ) : Measure ℝ := μ + μ.map (fun x => -x)

/-- Power-law density on a positive interval. -/
def band (p a b : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc a b)).withDensity (fun x : ℝ => ENNReal.ofReal (x ^ p))

lemma symm_apply (μ : Measure ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    symm μ s = μ s + μ ((fun x => -x) ⁻¹' s) := by
  rw [symm, Measure.add_apply, Measure.map_apply (by fun_prop) hs]

lemma symm_invariant (μ : Measure ℝ) : (symm μ).map (fun x => -x) = symm μ := by
  rw [symm, Measure.map_add _ _ (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def, add_comm]

lemma band_univ {p a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hp : -1 < p ∨ 0 < a ∧ p ≠ -1) :
    band p a b univ = ENNReal.ofReal ((b ^ (p + 1) - a ^ (p + 1)) / (p + 1)) := by
  have hn : 0 < a → (0 : ℝ) ∉ [[a,b]] := by
    intro h
    simp [uIcc_of_le hab, h.not_ge]
  have hi : IntervalIntegrable (fun x : ℝ => x ^ p) volume a b := by
    rcases hp with h | ⟨h,_⟩
    · exact intervalIntegrable_rpow' h
    · exact intervalIntegrable_rpow (Or.inr (hn h))
  rw [band, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi.1,
    ← intervalIntegral.integral_of_le hab,
    integral_rpow (hp.imp_right fun h => ⟨h.2, hn h.1⟩)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact Real.rpow_nonneg (ha.trans hx.1.le) _

lemma band_null_of_disjoint {a b p : ℝ} {s : Set ℝ}
    (h : Disjoint s (Ioc a b)) : band p a b s = 0 := by
  apply withDensity_absolutelyContinuous
  rw [Measure.restrict_apply' measurableSet_Ioc, Set.disjoint_iff_inter_eq_empty.mp h, measure_empty]

/-- The two moving atoms plus the truncated background current density. -/
def positiveCurrent (D ε L a β : ℝ) : Measure ℝ :=
  ENNReal.ofReal (β / 2) • Measure.dirac (ε / L) +
  ENNReal.ofReal (128 * L ^ 3 * D) • Measure.dirac (16 * ε * L ^ 3) +
  ENNReal.ofReal a • band (-(1 / 3 : ℝ)) (ε * L) D +
  ENNReal.ofReal (2 / 3) • band (-(1 / 3 : ℝ)) D 1

def current (D ε L a β : ℝ) : Measure ℝ := symm (positiveCurrent D ε L a β)

def zeroCurrent : Measure ℝ := symm (ENNReal.ofReal (2 / 3) • band (-(1 / 3 : ℝ)) 0 1)

def charge (D : ℝ) (I : Measure ℝ) : Measure ℝ :=
  I.withDensity (fun ω => ENNReal.ofReal (D ^ 2 / ω ^ 2))

theorem ward {D : ℝ} {I : Measure ℝ} (h0 : I {0} = 0) :
    (charge D I).withDensity (fun ω => ENNReal.ofReal (ω ^ 2)) = ENNReal.ofReal (D ^ 2) • I := by
  rw [charge, ← withDensity_mul I (by fun_prop) (by fun_prop), ← withDensity_const]
  apply withDensity_congr_ae
  have hz : ∀ᵐ ω ∂I, ω ≠ 0 := by simpa only [ae_iff, not_not, setOf_eq_eq_singleton] using h0
  filter_upwards [hz] with ω hω
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (pow_ne_zero _ hω)]

end Kpz.Transport.Scalar
