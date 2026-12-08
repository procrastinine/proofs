import Kpz.Transport.ScalarSupport

/-! # Lebesgue density of the zero-wavevector scalar current -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Kpz.Transport.Scalar

theorem zero_current_density : zeroCurrent =
    (volume.restrict (Icc (-1:ℝ) 1)).withDensity (fun w => ENNReal.ofReal ((2/3:ℝ)*|w|^(-(1/3:ℝ)))) := by
  let f := fun w : ℝ => ENNReal.ofReal ((2/3:ℝ)*|w|^(-(1/3:ℝ)))
  let P := Ioc (0:ℝ) 1
  let N := Ico (-1:ℝ) 0
  have hP : ENNReal.ofReal (2/3) • band (-(1/3:ℝ)) 0 1 = (volume.restrict P).withDensity f := by
    rw [band,← withDensity_smul _ (by fun_prop)]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with w hw
    change ENNReal.ofReal (2/3)*ENNReal.ofReal (w^(-(1/3:ℝ))) = _
    simp only [f,abs_of_pos hw.1,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2/3)]
  have hN : (volume.restrict P).map (fun w : ℝ => -w) = volume.restrict N := by
    have hs : (fun w : ℝ => -w) ⁻¹' N = P := by
      ext w; simp only [N,P,mem_preimage,mem_Ico,mem_Ioc]; constructor <;> rintro ⟨hw,hw'⟩ <;> constructor <;> linarith
    rw [← hs,← Measure.restrict_map measurable_neg measurableSet_Ico,Measure.map_neg_eq_self]
  have hM : ((volume.restrict P).withDensity f).map (fun w : ℝ => -w) = (volume.restrict N).withDensity f := by
    ext s hs
    rw [Measure.map_apply measurable_neg hs, withDensity_apply _ (measurable_neg hs),withDensity_apply _ hs,
      ← hN,setLIntegral_map hs (by dsimp [f]; fun_prop) measurable_neg]
    simp only [f,abs_neg]
  rw [zeroCurrent,symm,hP,hM,← withDensity_add_measure]
  congr 1
  change volume.restrict (Ioc (0:ℝ) 1) + volume.restrict (Ico (-1:ℝ) 0) = volume.restrict (Icc (-1:ℝ) 1)
  rw [restrict_Ico_eq_restrict_Ioc,add_comm,← Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc,Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num),restrict_Ioc_eq_restrict_Icc]

end Kpz.Transport.Scalar
