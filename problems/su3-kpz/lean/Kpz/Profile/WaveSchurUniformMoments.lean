module

public import Kpz.Profile.WaveSchurEdgeLaw

/-!
# Local uniformity of the moments in the real tilt
-/

@[expose] public section

noncomputable section

open Set Real Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace Kpz.Profile.Schur

open Painleve

variable (T : Tilt) {b : ℕ → ℝ} {y : ℝ}

lemma edge_even (y : ℝ) : (edgeLaw T |y| : Measure ℝ) = (edgeLaw T y : Measure ℝ) := by
  apply Measure.eq_of_cdf
  ext x
  rw [edge_cdf, edge_cdf, abs_abs]

lemma edge_continuous (x : ℝ) : Continuous (fun y => cdf (edgeLaw T y) x) := by
  simp_rw [edge_cdf]
  exact ((T.continuous_X x).comp_continuous continuous_abs abs_nonneg).mul
    ((T.continuous_Y x).comp_continuous continuous_abs abs_nonneg)

private lemma edge_envelope (hb : Tendsto b atTop (𝓝 y)) :
    ∀ᶠ i in atTop, Tail.Bound (edgeLaw T (b i)) (Mesh.tailBound (|y|+1)) := by
  filter_upwards [hb.abs.eventually_lt_const (lt_add_one _)] with i hi
  exact edge_bound T hi.le

theorem continuous_edgeLaw : Continuous (edgeLaw T) := by
  rw [continuous_iff_seqContinuous]
  intro b y hb
  exact Tail.weak (edge_envelope T hb) (fun x => ((edge_continuous T x).tendsto _).comp hb)

theorem continuous_power (k : ℕ) :
    Continuous (fun y => ∫ x, x^k ∂(edgeLaw T y : Measure ℝ)) := by
  rw [continuous_iff_seqContinuous]
  intro b y hb
  exact Tail.moment (edge_envelope T hb)
    (fun x => ((edge_continuous T x).tendsto _).comp hb) k

/-- A single mesh threshold works throughout a compact set of signed tilts. -/
theorem uniform_moments (k : ℕ) {K : Set ℝ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ M : Mesh, M.h < δ → ∀ y ∈ K,
      |(∫ x, x^k ∂(M.sample y : Measure ℝ)) -
        (∫ x, x^k ∂(edgeLaw T y : Measure ℝ))| < ε := by
  by_contra! h
  choose M hm b hb he using fun i : ℕ => h (1/((i:ℝ)+1)) (by positivity)
  have ht : Tendsto (fun i => (M i).h) atTop (𝓝 0) :=
    squeeze_zero (fun i => (M i).pos.le) (fun i => (hm i).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨y,_,φ,hφ,hy⟩ := hK.tendsto_subseq hb
  have h₁ := power_limit T (M := M ∘ φ) (ht.comp hφ.tendsto_atTop) hy k
  have h₂ := ((continuous_power T k).tendsto y).comp hy
  have hz := (h₁.sub h₂).abs
  rw [sub_self, abs_zero] at hz
  obtain ⟨i,hi⟩ := (hz.eventually_lt_const hε).exists
  exact (he (φ i)).not_gt hi

end Kpz.Profile.Schur
