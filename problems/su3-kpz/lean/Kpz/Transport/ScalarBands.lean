import Kpz.Transport.ScalarSupport
import Kpz.Transport.MomentumRow
import Kpz.Transport.ClippedCurrent

/-! # Scalar power-law bands and lower bounds for the clipped current -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Kpz.Transport.Scalar

def density (c a b : ℝ) := symm (ENNReal.ofReal c • band (-(1/3:ℝ)) a b)

lemma band_mono {a b A B : ℝ} (hA : A ≤ a) (hB : b ≤ B) (p : ℝ) : band p a b ≤ band p A B := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [band,band,withDensity_apply _ hs, withDensity_apply _ hs,Measure.restrict_restrict hs,Measure.restrict_restrict hs]
  exact lintegral_mono_set (inter_subset_inter_right _ (Ioc_subset_Ioc hA hB))

lemma symm_mono {μ ν : Measure ℝ} (h : μ ≤ ν) : symm μ ≤ symm ν :=
  add_le_add h (Measure.map_mono h measurable_neg)

lemma density_mono {c c' a b A B : ℝ} (hc : c ≤ c') (hA : A ≤ a) (hB : b ≤ B) :
    density c a b ≤ density c' A B := by
  apply symm_mono
  intro s
  simp only [Measure.smul_apply,smul_eq_mul]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hc) (band_mono hA hB _ s)

lemma density_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (w : ℝ) :
    density w a b + density w b c = density w a c := by
  rw [density,density,density,← symm_add,← smul_add,band_add hab hbc]

lemma density_le_I {x y c : ℝ} (hp : Parameters x y) (ha : c ≤ amplitude x y) (hc : c ≤ 2/3) :
    density c (x^9*y^3) 1 ≤ I x y := by
  rw [← density_add hp.cut_le (pow_le_one₀ hp.x_pos.le hp.x_le),I_decomp]
  apply add_le_add _ (density_mono hc le_rfl le_rfl)
  apply symm_mono
  exact Measure.le_add_left (show ENNReal.ofReal c • band (-(1/3:ℝ)) (x^9*y^3) (x^6) ≤ _ by
    intro s; simp [Measure.smul_apply,smul_eq_mul]; gcongr)

lemma density_supported {c a b : ℝ} {T : Set ℝ} (hT : MeasurableSet T)
    (he : (fun z : ℝ => -z) ⁻¹' T = T) (hs : Ioc a b ⊆ T) : density c a b Tᶜ = 0 := by
  rw [density,symm_apply _ hT.compl,preimage_compl,he]
  simp [band_null_of_disjoint (show Disjoint Tᶜ (Ioc a b) from
    disjoint_left.mpr fun z hz hi => hz (hs hi))]

lemma density_mass {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hab : a ≤ b) :
    density c a b univ = ENNReal.ofReal (3*c*(b^(2/3:ℝ)-a^(2/3:ℝ))) := by
  have hn := sub_nonneg.mpr (Real.rpow_le_rpow ha hab (by norm_num : (0:ℝ) ≤ 2/3))
  rw [density,symm_apply _ MeasurableSet.univ,preimage_univ,Measure.smul_apply,
    band_univ ha hab (Or.inl (by norm_num))]
  norm_num only [show -(1/3:ℝ)+1=2/3 by norm_num,smul_eq_mul]
  rw [← ENNReal.ofReal_mul hc,← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

lemma density_tail_moment {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 < a) (hab : a ≤ b) :
    moment (-1) (density c a b) = ENNReal.ofReal (6*c*(a^(-(1/3:ℝ))-b^(-(1/3:ℝ)))) := by
  have hn := sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos ha hab (by norm_num : -(1/3:ℝ) ≤ 0))
  rw [density,moment_symm,moment_smul,moment_band _ _ _ _ ha.le,band_univ ha.le hab (Or.inr ⟨ha,by norm_num⟩)]
  norm_num only [show (-1:ℝ) + -(1/3:ℝ) + 1 = -(1/3:ℝ) by norm_num]
  change ENNReal.ofReal 2 * (ENNReal.ofReal c * _) = _
  rw [← ENNReal.ofReal_mul hc,← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

lemma psi_density_lower {μ : Measure ℝ} [IsFiniteMeasure μ] {c a b h : ℝ}
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hab : a ≤ b) (hbh : b ≤ h) (hm : density c a b ≤ μ) :
    3*c*(b^(2/3:ℝ)-a^(2/3:ℝ)) ≤ psi μ h := by
  have hn := sub_nonneg.mpr (Real.rpow_le_rpow ha hab (by norm_num : (0:ℝ) ≤ 2/3))
  have hs := density_supported (c := c) measurableSet_Icc (ball_preimage_neg h)
    (show Ioc a b ⊆ Icc (-h) h from fun w hw => ⟨by linarith [hw.1],hw.2.trans hbh⟩)
  have hu := measure_add_measure_compl (μ := density c a b) (s := Icc (-h) h) measurableSet_Icc
  rw [hs,add_zero,density_mass hc ha hab] at hu
  unfold psi
  rw [← ENNReal.toReal_ofReal (by positivity : 0 ≤ 3*c*(b^(2/3:ℝ)-a^(2/3:ℝ))),← hu]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (hm _)

lemma rbar_moment (μ : Measure ℝ) (h : ℝ) : rbar μ h = (moment (-1) (μ.restrict {w | h ≤ |w|})).toReal := by
  rw [rbar,integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => inv_nonneg.mpr (abs_nonneg _))
    (by fun_prop : AEStronglyMeasurable (fun w : ℝ => |w|⁻¹) _)]
  simp [moment,Real.rpow_neg_one]

lemma rbar_moment_finite (μ : Measure ℝ) [IsFiniteMeasure μ] {h : ℝ} (hh : 0 < h) :
    moment (-1) (μ.restrict {w | h ≤ |w|}) < ∞ := by
  have hn : ∀ᵐ w ∂μ.restrict {w | h ≤ |w|}, ‖|w|⁻¹‖ ≤ h⁻¹ := by
    filter_upwards [ae_restrict_mem (measurableSet_le measurable_const measurable_abs)] with w hw
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_anti₀ hh hw
  have hi : Integrable (fun w : ℝ => |w|⁻¹) (μ.restrict {w | h ≤ |w|}) :=
    (integrable_const _).mono' (by fun_prop) hn
  simpa [moment,Real.rpow_neg_one] using (hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun w : ℝ => inv_nonneg.mpr (abs_nonneg w))).mp hi.hasFiniteIntegral

lemma rbar_density_lower {μ : Measure ℝ} [IsFiniteMeasure μ] {c a b h : ℝ}
    (hc : 0 ≤ c) (hh : 0 < h) (hha : h ≤ a) (hab : a ≤ b) (hm : density c a b ≤ μ) :
    6*c*(a^(-(1/3:ℝ))-b^(-(1/3:ℝ))) ≤ rbar μ h := by
  let T := {w : ℝ | h ≤ |w|}
  have hT : MeasurableSet T := measurableSet_le measurable_const measurable_abs
  have ha := hh.trans_le hha
  have hn := sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos ha hab (by norm_num : -(1/3:ℝ) ≤ 0))
  have hs := density_supported (c := c) hT (show (fun z : ℝ => -z) ⁻¹' T = T by ext z; simp [T])
    (show Ioc a b ⊆ T from fun z hz => (hha.trans hz.1.le).trans (le_abs_self z))
  have hr : (density c a b).restrict T = density c a b := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hs)
  rw [rbar_moment,← ENNReal.toReal_ofReal (by positivity : 0 ≤ 6*c*(a^(-(1/3:ℝ))-b^(-(1/3:ℝ)))),
    ← density_tail_moment hc ha hab]
  apply ENNReal.toReal_mono (rbar_moment_finite _ hh).ne
  rw [← hr]
  exact lintegral_mono' (Measure.restrict_mono subset_rfl hm) (fun _ => le_rfl)

end Kpz.Transport.Scalar
