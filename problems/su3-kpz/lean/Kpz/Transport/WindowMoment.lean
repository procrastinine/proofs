import Kpz.Transport.BondTail
import Kpz.Transport.Tauberian

/-!
# From current mass in a frequency interval to a time-domain bound

On a dyadic shell beginning at a, the kernel is at most 4/a².
A mass bound with exponent at most one grows by at most a factor
of two when the radius doubles, so the outer shells sum geometrically.
-/

noncomputable section

open MeasureTheory Filter Topology Set Kpz.ZeroMomentum

namespace Kpz.Transport

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {p C : ℝ}

lemma no_atom_of_window (hp : 0 < p)
    (h : ∀ v : ℝ, 0 < v → μ.real (Icc (-v) v) ≤ C * v^p) :
    μ {0} = 0 := by
  have ht : Tendsto (fun v : ℝ => C * v ^ p) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hp.ne'] using
      ((continuous_id'.rpow_const (fun _ => Or.inr hp.le)).continuousWithinAt
        (s := Ioi 0) (x := 0)).tendsto.const_mul C
  have hm : μ.real {0} ≤ 0 := by
    refine ge_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact (measureReal_mono (singleton_subset_iff.mpr
      (show (0 : ℝ) ∈ Icc (-v) v from ⟨neg_nonpos.mpr (le_of_lt hv), le_of_lt hv⟩))).trans (h v hv)
  exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hm measureReal_nonneg) |>.resolve_right
    (measure_ne_top _ _)

private lemma kernel_tail (hp : 0 ≤ p) (hp' : p ≤ 1) (hc : 0 ≤ C)
    (h : ∀ v : ℝ, 0 < v → μ.real (Icc (-v) v) ≤ C * v^p) (t : ℝ)
    (n : ℕ) {a : ℝ} (ha : 0 < a) (hn : 1 ≤ 2^n * a) :
    (∫ ω in {ω : ℝ | a ≤ |ω|}, kernT t ω ∂μ) ≤ (16 * C + 4 * μ.real univ) * a^p / a^2 := by
  have hi : Integrable (kernT t) μ := integrable_kernT t
  have hb (a : ℝ) (ha : 0 < a) (S : Set ℝ) (hs : MeasurableSet S) (hw : ∀ ω ∈ S, a ≤ |ω|) :
      (∫ ω in S, kernT t ω ∂μ) ≤ μ.real S * (4 / a^2) := by
    calc _ ≤ ∫ _ω in S, 4 / a^2 ∂μ := setIntegral_mono_on hi.integrableOn
            (integrable_const _).integrableOn hs fun ω hω => kernT_bound_away t ha (hw ω hω)
         _ = _ := by rw [setIntegral_const, smul_eq_mul]
  induction n generalizing a with
  | zero =>
    rw [pow_zero, one_mul] at hn
    refine (hb a ha _ (measurableSet_le measurable_const continuous_abs.measurable)
      (fun _ hω => hω)).trans ?_
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hn hp))
    linarith [measureReal_mono (μ := μ) (subset_univ {ω : ℝ | a ≤ |ω|})]
  | succ n ih =>
    let S := {ω : ℝ | a ≤ |ω| ∧ |ω| < 2*a}
    let U := {ω : ℝ | 2*a ≤ |ω|}
    have hm : MeasurableSet S := (measurableSet_le measurable_const continuous_abs.measurable).inter
      (measurableSet_lt continuous_abs.measurable measurable_const)
    have hu : MeasurableSet U := measurableSet_le measurable_const continuous_abs.measurable
    have hs : {ω : ℝ | a ≤ |ω|} = S ∪ U := by
      ext ω; simp only [mem_ofPred_eq, mem_union, S, U]; grind
    have hd : Disjoint S U := disjoint_left.mpr fun _ hS hU => not_lt.mpr hU hS.2
    have h2 : 0 < 2*a := by positivity
    have hS : μ.real S ≤ C * (2*a)^p :=
      (measureReal_mono (show S ⊆ Icc (-(2*a)) (2*a) from fun _ hω => abs_le.mp (le_of_lt hω.2))).trans (h _ h2)
    rw [hs, setIntegral_union hd hu hi.integrableOn hi.integrableOn]
    rw [pow_succ, mul_assoc] at hn
    refine (add_le_add ((hb a ha S hm (fun _ hω => hω.1)).trans
      (mul_le_mul_of_nonneg_right hS (by positivity))) (ih h2 hn)).trans ?_
    have hpow : (2*a)^p ≤ 2 * a^p := by
      rw [Real.mul_rpow (by norm_num) ha.le]
      exact mul_le_mul_of_nonneg_right (by simpa using
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp')) (by positivity)
    calc _ ≤ C * (2 * a^p) * (4/a^2) + (16 * C + 4 * μ.real univ) * (2 * a^p) / (2*a)^2 := by gcongr
         _ ≤ _ := by
           field_simp
           linarith [measureReal_nonneg (μ := μ) (s := univ)]

theorem moment_of_window (hp : 0 ≤ p) (hp' : p ≤ 1) (hc : 0 ≤ C)
    (h : ∀ v : ℝ, 0 < v → μ.real (Icc (-v) v) ≤ C * v^p) {t : ℝ} (ht : 0 < t) :
    (∫ ω, kernT t ω ∂μ) ≤ (17 * C + 4 * μ.real univ) * t ^ (2 - p) := by
  have hi : Integrable (kernT t) μ := integrable_kernT t
  have ha : 0 < t⁻¹ := by positivity
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt t (show (1 : ℝ) < 2 by norm_num)
  have h1 : 1 ≤ (2:ℝ)^n * t⁻¹ := by rw [← div_eq_mul_inv, one_le_div ht]; exact hn.le
  have hu := kernel_tail hp hp' hc h t n ha h1
  let U := {ω : ℝ | t⁻¹ ≤ |ω|}
  have hm : MeasurableSet U := measurableSet_le measurable_const continuous_abs.measurable
  have hl : (∫ ω in Uᶜ, kernT t ω ∂μ) ≤ C * (t⁻¹)^p * t^2 := by
    calc _ ≤ ∫ _ω in Uᶜ, t^2 ∂μ := setIntegral_mono_on hi.integrableOn
            (integrable_const _).integrableOn hm.compl fun ω _ => kernT_le t ω
         _ ≤ _ := by
           rw [setIntegral_const, smul_eq_mul]
           refine mul_le_mul_of_nonneg_right ((measureReal_mono ?_).trans (h _ ha)) (sq_nonneg _)
           exact fun _ hω => abs_le.mp (le_of_not_ge hω)
  rw [← integral_add_compl hm hi]
  refine (add_le_add hu hl).trans_eq ?_
  rw [Real.inv_rpow ht.le, Real.rpow_sub ht, Real.rpow_two, inv_pow, div_inv_eq_mul]
  ring

end Kpz.Transport
