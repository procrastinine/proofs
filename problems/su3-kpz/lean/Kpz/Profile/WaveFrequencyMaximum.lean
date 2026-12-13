import Kpz.Profile.WaveFrequencyPair
import Kpz.Profile.WaveFrequencyFubini

/-!
# Strict bounds for the moment of the maximum

A positive tail at arbitrarily high frequencies guarantees both
positive mass on a compact interval and positive mass outside that
interval. Independence then makes the maximum strictly larger in
expectation than a single sample, and strictly smaller than the sum.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Kpz.Profile

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ ν : ProbabilityMeasure ℝ}

namespace Nonlinear

variable {p : ℝ}

lemma split_law {b : ℝ} (hb : 0 < b)
    (ht : Tendsto (fun r : ℝ => r^(4/3:ℝ)*Frequency.tail μ r) atTop (𝓝 b)) :
    ∃ R : ℝ, 0 < R ∧
      0 < (μ : Measure ℝ) {x | |x| ≤ R} ∧
      0 < (μ : Measure ℝ) {x | R < |x|} := by
  have he : ∃ n : ℕ, 0 < (μ : Measure ℝ) {x | |x| ≤ n} := by
    by_contra! h
    have hu : (⋃ n : ℕ, {x : ℝ | |x| ≤ n}) = univ := by
      ext x
      exact iff_true_intro (Set.mem_iUnion.mpr (exists_nat_ge |x|))
    have hz := measure_iUnion_null (μ := (μ : Measure ℝ)) (s := fun n : ℕ => {x : ℝ | |x| ≤ n})
      (fun n => le_zero_iff.mp (h n))
    rw [hu,measure_univ] at hz
    exact one_ne_zero hz
  obtain ⟨n,hn⟩ := he
  obtain ⟨R,hR,hR',hr⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((eventually_ge_atTop (n:ℝ)).and (ht.eventually (lt_mem_nhds hb)))).exists
  refine ⟨R,hR,hn.trans_le (measure_mono (fun x hx => le_trans hx hR')),?_⟩
  have hpos : 0 < Frequency.tail μ R :=
    pos_of_mul_pos_right hr (by positivity)
  exact ENNReal.toReal_pos_iff.mp hpos |>.1

lemma maxMoment_strict (hp : 0 < p)
    (hi : Integrable (fun x => |x|^p) (μ : Measure ℝ)) {R : ℝ}
    (hR : 0 < R) (hl : 0 < (μ : Measure ℝ) {x | |x| ≤ R})
    (hu : 0 < (μ : Measure ℝ) {x | R < |x|}) :
    freqMoment μ p < maxMoment μ p ∧ maxMoment μ p < 2*freqMoment μ p := by
  let ν := (μ : Measure ℝ).prod (μ : Measure ℝ)
  let f (z : ℝ × ℝ) := |z.1|^p
  let g (z : ℝ × ℝ) := |z.2|^p
  let M (z : ℝ × ℝ) := (max |z.1| |z.2|)^p
  have hf : Integrable f ν := hi.comp_fst _
  have hg : Integrable g ν := hi.comp_snd _
  have hm : Integrable M ν := integrable_max hp.le hi
  have hfm : (∫ z, f z ∂ν) = freqMoment μ p := by
    rw [show (∫ z, f z ∂ν) = _ from integral_fun_fst (μ := (μ : Measure ℝ))
      (ν := (μ : Measure ℝ)) (fun x => |x|^p),probReal_univ,one_smul]
    rfl
  have hgm : (∫ z, g z ∂ν) = freqMoment μ p := by
    rw [show (∫ z, g z ∂ν) = _ from integral_fun_snd (μ := (μ : Measure ℝ))
      (ν := (μ : Measure ℝ)) (fun x => |x|^p),probReal_univ,one_smul]
    rfl
  constructor
  · change freqMoment μ p < ∫ z, M z ∂ν
    rw [← hfm,← sub_pos,← integral_sub hm hf]
    apply (integral_pos_iff_support_of_nonneg _ (hm.sub hf)).mpr
    · refine lt_of_lt_of_le (show 0 < ν ({x | |x| ≤ R} ×ˢ {x | R < |x|}) from
        by unfold ν; rw [Measure.prod_prod];exact ENNReal.mul_pos hl.ne' hu.ne') (measure_mono ?_)
      rintro ⟨x,y⟩ ⟨hx,hy⟩
      have hxy : |x| < |y| := lt_of_le_of_lt hx hy
      change (max |x| |y|)^p - |x|^p ≠ 0
      rw [max_eq_right hxy.le]
      exact (sub_pos.mpr (Real.rpow_lt_rpow (abs_nonneg _) hxy hp)).ne'
    intro z
    exact sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg _) (le_max_left _ _) hp.le)
  have hfg : Integrable (fun z => f z + g z) ν := hf.add hg
  change (∫ z, M z ∂ν) < 2 * freqMoment μ p
  rw [two_mul,← hfm,show (∫ z, f z ∂ν) + ∫ z, f z ∂ν =
    (∫ z, f z ∂ν) + ∫ z, g z ∂ν by rw [hfm,hgm],
    ← integral_add hf hg,← sub_pos,← integral_sub hfg hm]
  apply (integral_pos_iff_support_of_nonneg _ ((hf.add hg).sub hm)).mpr
  · refine lt_of_lt_of_le (show 0 < ν ({x | R < |x|} ×ˢ {x | R < |x|}) from
      by unfold ν; rw [Measure.prod_prod];exact ENNReal.mul_pos hu.ne' hu.ne') (measure_mono ?_)
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have h₁ : 0 < |x| := hR.trans hx
    have h₂ : 0 < |y| := hR.trans hy
    change |x|^p + |y|^p - (max |x| |y|)^p ≠ 0
    rw [Real.rpow_max h₁.le h₂.le hp.le]
    exact (sub_pos.mpr (max_lt (lt_add_of_pos_right _ (by positivity))
      (lt_add_of_pos_left _ (by positivity)))).ne'
  intro z
  change 0 ≤ |z.1|^p + |z.2|^p - (max |z.1| |z.2|)^p
  rw [Real.rpow_max (abs_nonneg _) (abs_nonneg _) hp.le]
  exact sub_nonneg.mpr (max_le (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_left (by positivity)))

end Nonlinear
end Kpz.Profile
