import Kpz.EasyAxis.Window

/-!
# What the row inequalities at zero wavevector do not exclude

The symmetric measure `I = 4δ_{h₁} + 4δ_{-h₁}` with `h₁ = 2.4 η` has the mass `8` of the current
measure of the XXZ chain and satisfies the same row inequalities for every `s`, `θ` and `h`
(`twoAtoms_rows`), although its second moment `∫ κ_t dI` is at most `5.6/η²` for every time and its
clipped inverse moment is less than `3.34/η` (xxz:prop:two-atom). So these inequalities alone do not
give superdiffusion, and the bounds in `Kpz.EasyAxis.Window` have the largest order in `η` that they
allow.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Kpz.EasyAxis

open Kpz.Setting Kpz.Transport Kpz.ZeroMomentum Kpz.Fibre

variable {η : ℝ}

/-- `4δ_{h₁} + 4δ_{-h₁}` with `h₁ = 2.4 η`. -/
def twoAtoms (η : ℝ) : Measure ℝ :=
  (4 : ℝ≥0∞) • Measure.dirac (2.4 * η) + (4 : ℝ≥0∞) • Measure.dirac (-(2.4 * η))

lemma twoAtoms_mass (η : ℝ) : twoAtoms η univ = 8 := by
  simp only [twoAtoms, _root_.add_apply, _root_.smul_apply, measure_univ, smul_eq_mul, mul_one]
  norm_num

instance (η : ℝ) : IsFiniteMeasure (twoAtoms η) :=
  ⟨by rw [twoAtoms_mass]; exact ENNReal.ofNat_lt_top⟩

/-- The measure is symmetric. -/
lemma twoAtoms_symm (η : ℝ) : (twoAtoms η).map Neg.neg = twoAtoms η := by
  unfold twoAtoms
  rw [Measure.map_add _ _ measurable_neg, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' measurable_neg, Measure.map_dirac' measurable_neg, neg_neg, add_comm]
  all_goals exact measurable_neg.aemeasurable

lemma integral_twoAtoms (f : ℝ → ℝ) :
    ∫ ω, f ω ∂(twoAtoms η) = 4 * f (2.4 * η) + 4 * f (-(2.4 * η)) := by
  have hi : ∀ a : ℝ, Integrable f ((4 : ℝ≥0∞) • Measure.dirac a) := fun a =>
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  unfold twoAtoms
  rw [integral_add_measure (hi _) (hi _), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num

/-- `G_s(θ) ≤ √8 H_s(θ)`, the limit `h → ∞` of the row inequality of the chain. -/
lemma rowCurrent_le_defect (hη : 0 < η) (s : ℕ) (θ : ℝ) :
    rowCurrent η s θ ≤ Real.sqrt (rowDefect η s θ) * Real.sqrt 8 := by
  have h1 : ∀ h : ℝ, 0 < h →
      rowCurrent η s θ ≤ Real.sqrt (rowDefect η s θ) * Real.sqrt 8 + 8 / h := by
    intro h hh
    refine (row_zero s hη θ hh).trans (add_le_add (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)) ?_)
    · have h2 : (bond η).Ik charge 0 (Icc (-h) h) ≤ 8 := by
        rw [← current_mass η 0]; exact measure_mono (subset_univ _)
      exact (ENNReal.toReal_mono (by norm_num) h2).trans (by norm_num)
    · refine (tail_le_clippedCurrent _ hh).trans ?_
      refine (integral_mono (integrable_clippedInv _ hh) (integrable_const _)
        (clippedInv_le hh)).trans (le_of_eq ?_)
      rw [integral_const, Measure.real, current_mass]
      norm_num [div_eq_mul_inv]
  have h2 : Tendsto (fun h : ℝ => Real.sqrt (rowDefect η s θ) * Real.sqrt 8 + 8 / h) atTop
      (𝓝 (Real.sqrt (rowDefect η s θ) * Real.sqrt 8 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  rw [add_zero] at h2
  exact ge_of_tendsto h2 (eventually_atTop.2 ⟨1, fun h hh => h1 h (by linarith)⟩)

/-- **The two-atom measure satisfies every row inequality** (xxz:prop:two-atom). -/
theorem twoAtoms_rows (hη : 0 < η) (hη' : η ≤ 1 / 4) : RowInequalities η (twoAtoms η) := by
  intro s θ h hh
  by_cases h1 : 2.4 * η ≤ h
  · have h2 : twoAtoms η (Icc (-h) h) = 8 := by
      have e1 : Measure.dirac (2.4 * η) (Icc (-h) h) = 1 :=
        Measure.dirac_apply_of_mem ⟨by linarith, h1⟩
      have e2 : Measure.dirac (-(2.4 * η)) (Icc (-h) h) = 1 :=
        Measure.dirac_apply_of_mem ⟨by linarith, by linarith⟩
      simp only [twoAtoms, _root_.add_apply, _root_.smul_apply, e1, e2, smul_eq_mul, mul_one]
      norm_num
    rw [h2]
    refine (rowCurrent_le_defect hη s θ).trans ?_
    norm_num
    exact integral_nonneg fun ω => inv_nonneg.2 (abs_nonneg ω)
  · have h1 := (not_le.1 h1).le
    have hm : MeasurableSet {ω : ℝ | h ≤ |ω|} := measurableSet_le measurable_const measurable_norm
    have h2 : ∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂(twoAtoms η) = 8 / (2.4 * η) := by
      rw [← integral_indicator hm, integral_twoAtoms]
      have a1 : |2.4 * η| = 2.4 * η := abs_of_pos (by positivity)
      have m1 : (2.4 * η) ∈ {ω : ℝ | h ≤ |ω|} := by rw [mem_ofPred_eq, a1]; exact h1
      have m2 : (-(2.4 * η)) ∈ {ω : ℝ | h ≤ |ω|} := by rw [mem_ofPred_eq, abs_neg, a1]; exact h1
      rw [indicator_of_mem m1, indicator_of_mem m2, abs_neg, a1]
      field_simp; norm_num
    rw [h2]
    have h3 := (rowCurrent_lt s hη hη' θ).le
    have h4 : 3.31 / η ≤ 8 / (2.4 * η) := by
      rw [div_le_div_iff₀ hη (by positivity)]; nlinarith
    have h5 := mul_nonneg (Real.sqrt_nonneg (rowDefect η s θ))
      (Real.sqrt_nonneg ((twoAtoms η (Icc (-h) h)).toReal))
    linarith

/-- The second moment of the two-atom measure is bounded in time. -/
theorem twoAtoms_moment (hη : 0 < η) (t : ℝ) : kernMoment (twoAtoms η) t ≤ 5.6 / η ^ 2 := by
  unfold kernMoment
  rw [integral_twoAtoms]
  have h1 : ∀ ω : ℝ, ω ≠ 0 → kernT t ω ≤ 4 / ω ^ 2 := fun ω hω => by
    unfold kernT
    rw [ite_eq_right hω]
    exact div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos (ω * t)]) (sq_nonneg ω)
  have h2 := h1 (2.4 * η) (by positivity)
  have h3 := h1 (-(2.4 * η)) (neg_ne_zero.2 (by positivity))
  rw [neg_sq] at h3
  have h4 : 32 / (2.4 * η) ^ 2 ≤ 5.6 / η ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg η]
  calc _ ≤ 4 * (4 / (2.4 * η) ^ 2) + 4 * (4 / (2.4 * η) ^ 2) := by linarith
    _ = 32 / (2.4 * η) ^ 2 := by ring
    _ ≤ _ := h4

/-- The clipped inverse moment of the two-atom measure is constant below `h₁`. -/
theorem twoAtoms_clipped (hη : 0 < η) {h : ℝ} (hh : h ≤ 2.4 * η) :
    clippedCurrent (twoAtoms η) h = 8 / (2.4 * η) ∧ 8 / (2.4 * η) < 3.34 / η := by
  constructor
  · unfold clippedCurrent
    rw [integral_twoAtoms]
    unfold clippedInv
    rw [abs_neg, abs_of_pos (by positivity : 0 < 2.4 * η), max_eq_right hh]
    field_simp; norm_num
  · rw [div_lt_div_iff₀ (by positivity) hη]; nlinarith

/-- The bounds of `Kpz.EasyAxis.Window` for the two-atom measure. -/
theorem twoAtoms_window (hη : 0 < η) (hη' : η ≤ 1 / 4) :
    (∀ h, 0 < h → h ≤ 1 → min (1 / 70 * h ^ (-(1 : ℝ) / 3)) (1 / (4 * η))
      ≤ clippedCurrent (twoAtoms η) h) ∧
    (∀ T, 1 ≤ T → 11 / 12 * min (1 / 70 * T ^ ((1 : ℝ) / 3)) (1 / (4 * η))
      ≤ ∫ t in Ioc 0 T, kernMoment (twoAtoms η) t / t ^ 2) ∧
    (η ≤ 1 / 200 → 0.04 / (η * Real.log (1 / η))
      ≤ sSup ((fun t => kernMoment (twoAtoms η) t / t) '' Icc 1 ((17.5 / η) ^ 3))) :=
  ⟨fun _ hh hh1 => clipped_of_rows (twoAtoms_rows hη hη') hη hη' hh hh1,
    fun _ hT => average_of_rows (twoAtoms_rows hη hη') hη hη' hT,
    fun h => (sup_of_rows (twoAtoms_rows hη hη') (twoAtoms_mass η) hη h).2⟩

end Kpz.EasyAxis
