import Kpz.Transport.ScalarCurrent

/-! # Supports, reflection symmetry and the common current outside the core -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Kpz.Transport.Scalar

lemma symm_band_supported {a b c v p : ℝ} (ha : 0 ≤ a) (hb : b ≤ v) (hv : 0 ≤ v) :
    symm (ENNReal.ofReal c • band p a b) (Icc (-v) v)ᶜ = 0 := by
  have hz : band p a b (Icc (-v) v)ᶜ = 0 := by
    apply band_null_of_disjoint
    exact Set.disjoint_left.mpr fun z hz hz' => hz ⟨by linarith [hz'.1], hz'.2.trans hb⟩
  rw [symm_apply _ measurableSet_Icc.compl, preimage_compl, ball_preimage_neg]
  simp [hz]

lemma zeroCore_supported (x : ℝ) : zeroCore x (Icc (-(x^6)) (x^6))ᶜ = 0 :=
  symm_band_supported le_rfl le_rfl (by positivity)

lemma I_supported {x y : ℝ} (h : Parameters x y) : I x y (Icc (-1) 1)ᶜ = 0 := by
  have hle := pow_le_one₀ h.x_pos.le h.x_le (n := 6)
  have hsub : (Icc (-1:ℝ) 1)ᶜ ⊆ (Icc (-(x^6)) (x^6))ᶜ :=
    compl_subset_compl.mpr (Icc_subset_Icc (by linarith) hle)
  rw [I_decomp, Measure.add_apply, measure_mono_null hsub (core_supported h),
    show outer x (Icc (-1) 1)ᶜ = 0 from symm_band_supported (by positivity) le_rfl (by norm_num), zero_add]

lemma zeroCurrent_supported : zeroCurrent (Icc (-1) 1)ᶜ = 0 :=
  symm_band_supported le_rfl le_rfl (by norm_num)

lemma S_supported {x y : ℝ} (h : Parameters x y) : S x y (Icc (-1) 1)ᶜ = 0 :=
  withDensity_absolutelyContinuous _ _ (I_supported h)

theorem equal_off_core {x y : ℝ} (h : Parameters x y) :
    (I x y).restrict (Icc (-(x^6)) (x^6))ᶜ = zeroCurrent.restrict (Icc (-(x^6)) (x^6))ᶜ := by
  rw [I_decomp, zero_decomp h.x_pos.le h.x_le, Measure.restrict_add, Measure.restrict_add,
    Measure.restrict_eq_zero.mpr (core_supported h), Measure.restrict_eq_zero.mpr (zeroCore_supported x)]

lemma charge_invariant {μ : Measure ℝ} (h : μ.map (fun x => -x) = μ) (D : ℝ) :
    (charge D μ).map (fun x => -x) = charge D μ := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs,charge,withDensity_apply _ (measurable_neg hs),withDensity_apply _ hs]
  calc _ = ∫⁻ x in s, ENNReal.ofReal (D^2/x^2) ∂(μ.map (fun z => -z)) := by
             rw [setLIntegral_map hs (by fun_prop) measurable_neg]
             simp
       _ = _ := by rw [h]

lemma S_invariant (x y : ℝ) : (S x y).map (fun z => -z) = S x y :=
  charge_invariant (symm_invariant _) _

lemma zeroCurrent_ball {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) :
    zeroCurrent (Icc (-v) v) = ENNReal.ofReal (2*v^(2/3:ℝ)) := by
  have hband : band (-(1/3:ℝ)) 0 1 (Icc (-v) v) = band (-(1/3:ℝ)) 0 v univ := by
    rw [band,band,withDensity_apply _ measurableSet_Icc,withDensity_apply _ .univ,setLIntegral_univ,
      Measure.restrict_restrict measurableSet_Icc]
    have hs : Icc (-v) v ∩ Ioc 0 1 = Ioc 0 v := by
      ext w; simp only [mem_inter_iff,mem_Icc,mem_Ioc]
      constructor
      · rintro ⟨h,h'⟩; exact ⟨h'.1,h.2⟩
      · rintro ⟨h,h'⟩; exact ⟨⟨by linarith,h'⟩,h,h'.trans hv1⟩
    rw [hs]
  rw [zeroCurrent,symm_apply _ measurableSet_Icc,ball_preimage_neg,Measure.smul_apply,hband,
    band_univ le_rfl hv.le (Or.inl (by norm_num))]
  norm_num only [show -(1/3:ℝ)+1 = 2/3 by norm_num, Real.zero_rpow (by norm_num : (2/3 : ℝ) ≠ 0), sub_zero,smul_eq_mul]
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2/3),← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

end Kpz.Transport.Scalar
