import Kpz.Profile.ScatterMarkBase

/-!
# The coupled intensity estimates

The scale N affects only the quantum threshold. We can therefore
normalize the dominating density once for each classical cutoff and
each test point. The discrepancy estimate is the integral of the
pointwise difference of the two thresholds.
-/

noncomputable section

open Set MeasureTheory

namespace Kpz.Profile.Scatter.Cell

variable {d : ℕ} {C : Cutoff} {ε N R B D : ℝ}

def rapidity (p : Mark d) := p.1.2.2

lemma measurable_rapidity (d : ℕ) : Measurable (rapidity (d := d)) :=
  (measurable_snd.comp measurable_snd).comp measurable_fst

def law (d : ℕ) (hb : 1 ≤ B) (ε x t : ℝ) : FiniteMeasure (Mark d) :=
  (majorant_density d hb ε x t).law

structure Window (C : Cutoff) (d : ℕ) (B ε N : ℝ) : Prop where
  bounds : UniformBounds C d B
  dimension : 1 ≤ d
  positive : 0 < ε
  small : ε < 1/4
  scale : 0 < N
  wide : 4 ≤ ε * N

namespace Window

variable (w : Window C d B ε N) (x t : ℝ)

include w

lemma quantum_le (y : Label d) :
    quantumRate C d ε N x t y ≤ majorant d B ε x t y :=
  (signed_comparison (w.bounds.bound y.1.1) w.dimension (height_pos _) w.positive
    w.small w.scale w.wide x t y.2.1 y.2.2 y.1.2).1

lemma classical_le (y : Label d) :
    classicalRate C d ε x t y ≤ majorant d B ε x t y :=
  (signed_comparison (w.bounds.bound y.1.1) w.dimension (height_pos _) w.positive
    w.small w.scale w.wide x t y.2.1 y.2.2 y.1.2).2.1

lemma disparity_le (y : Label d) :
    |quantumRate C d ε N x t y - classicalRate C d ε x t y| ≤ majorant d B ε x t y / N :=
  (signed_comparison (w.bounds.bound y.1.1) w.dimension (height_pos _) w.positive
    w.small w.scale w.wide x t y.2.1 y.2.2 y.1.2).2.2

lemma quantum_density : Density (base d) (quantumRate C d ε N x t) :=
  (majorant_density d w.bounds.one ε x t).mono (quantumRate_measurable _ _ _ _ _ _)
    (fun _ => part_nonneg _ _) (w.quantum_le x t)

lemma classical_density : Density (base d) (classicalRate C d ε x t) :=
  (majorant_density d w.bounds.one ε x t).mono
    (classicalRate_measurable C w.dimension w.positive _ _)
    (fun _ => part_nonneg _ _) (w.classical_le x t)

lemma unmatched :
    (law d w.bounds.one ε x t : Measure (Mark d)).real
      (mismatch (quantumRate C d ε N x t) (classicalRate C d ε x t)) ≤
      marginal d B ε x t * 2 / N := by
  have h := majorant_density d w.bounds.one ε x t
  have hq := w.quantum_density x t
  have hc := w.classical_density x t
  rw [law, h.count_mismatch hq hc (w.quantum_le x t) (w.classical_le x t)]
  refine (integral_mono (hq.integrable.sub hc.integrable).abs
    (h.integrable.div_const N) (w.disparity_le x t)).trans_eq ?_
  rw [integral_div, majorant_mass]

variable [NeZero (d - 1)]

lemma rapidity_count {S : Set ℝ} (hs : MeasurableSet S) :
    let ρ := law d w.bounds.one ε x t
    (ρ.mass : ℝ) * (ρ.normalize : Measure (Mark d)).real (rapidity ⁻¹' S) =
      marginal d B ε x t * ∫ v in S, tail v := by
  have h := majorant_density d w.bounds.one ε x t
  dsimp only
  rw [mass_normalize_real]
  exact (h.count_preimage ((measurable_snd.comp measurable_snd) hs)).trans
    (majorant_marginal d B ε x t hs)

theorem marks (hR : 0 < R) (hD : 16 * d * B ≤ D) :
    let ρ := law d w.bounds.one ε x t
    MarkBounds ρ.mass ρ.normalize rapidity
      (mismatch (quantumRate C d ε N x t) (classicalRate C d ε x t))
      N R (D * ((1 + |x| + |t|) / ε) ^ 6) := by
  have h := majorant_density d w.bounds.one ε x t
  have hb : marginal d B ε x t * 2 ≤ D * ((1 + |x| + |t|) / ε) ^ 6 := by
    refine (mul_le_mul_of_nonneg_right (marginal_le d w.bounds.one w.positive w.small x t)
      (show (0 : ℝ) ≤ 2 by norm_num)).trans ?_
    rw [scaleBound, show (2 * d * (4 * B * ((1 + |x| + |t|) / ε) ^ 6)) * 2 =
      16 * d * B * ((1 + |x| + |t|) / ε) ^ 6 by ring]
    exact mul_le_mul_of_nonneg_right hD (by positivity)
  have hV (S : Set ℝ) (hs : MeasurableSet S) (hc : (∫ v in S, tail v) ≤ 2 / R) :
      let ρ := law d w.bounds.one ε x t
      (ρ.mass : ℝ) * (ρ.normalize : Measure (Mark d)).real (rapidity ⁻¹' S) ≤
        D * ((1 + |x| + |t|) / ε) ^ 6 / R := by
    refine (w.rapidity_count x t hs).le.trans ?_
    refine (mul_le_mul_of_nonneg_left hc (marginal_pos d w.bounds.one ε x t)).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hb hR.le
  refine ⟨measurable_rapidity d,
    measurable_mismatch (w.quantum_density x t).measurable (w.classical_density x t).measurable,
    ?_, ?_, ?_, ?_⟩
  · rw [law, h.integral_mass, majorant_mass]
    exact hb
  · rw [mass_normalize_real]
    exact (w.unmatched x t).trans (div_le_div_of_nonneg_right hb w.scale.le)
  · exact hV {v | R < |v|} (measurableSet_lt measurable_const measurable_id.abs) (tail_large hR)
  intro a
  exact hV {v | |a - v| < 1 / R}
    (measurableSet_lt (measurable_const.sub measurable_id).abs measurable_const) (tail_interval hR a)

end Window

end Kpz.Profile.Scatter.Cell
