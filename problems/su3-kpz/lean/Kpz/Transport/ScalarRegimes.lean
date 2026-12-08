import Kpz.Transport.ScalarBands
import Kpz.Transport.ScalarComparison

/-! # Scalar current bounds in the three frequency regimes -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace Kpz.Transport.Scalar

private lemma finite_density {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hab : a ≤ b) :
    IsFiniteMeasure (density c a b) := ⟨by rw [density_mass hc ha hab]; finiteness⟩

private lemma scale_cube {h : ℝ} (hh : 0 < h) : (h^(1/3:ℝ))^3 = h := by
  rw [← Real.rpow_mul_natCast hh.le]; norm_num

private lemma scale_sq {h : ℝ} (hh : 0 < h) : h^(2/3:ℝ) = (h^(1/3:ℝ))^2 := by
  rw [← Real.rpow_mul_natCast hh.le]; norm_num

lemma scalar_zero_clipped {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    6 / h^(1/3:ℝ) - 4 ≤ clippedCurrent zeroCurrent h := by
  have : IsFiniteMeasure (density (2/3) 0 h) := finite_density (by norm_num) le_rfl hh.le
  have : IsFiniteMeasure (density (2/3) h 1) := finite_density (by norm_num) hh.le hh1
  have ψ := psi_density_lower (μ := density (2/3) 0 h) (by norm_num : (0:ℝ) ≤ 2/3) le_rfl hh.le le_rfl le_rfl
  have R := rbar_density_lower (μ := density (2/3) h 1) (by norm_num : (0:ℝ) ≤ 2/3) hh le_rfl hh1 le_rfl
  have H := (div_le_div_of_nonneg_right ψ hh.le).trans (mass_div_le_clippedCurrent _ hh)
  have H' := R.trans (tail_le_clippedCurrent _ hh)
  change _ ≤ clippedCurrent (density (2/3) 0 1) h
  rw [← density_add hh.le hh1,clippedCurrent,integral_add_measure (integrable_clippedInv _ hh) (integrable_clippedInv _ hh)]
  change _ ≤ clippedCurrent _ h + clippedCurrent _ h
  refine (le_of_eq ?_).trans (add_le_add H H')
  rw [Real.rpow_neg hh.le,scale_sq hh,Real.one_rpow,Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)]
  set v := h^(1/3:ℝ)
  have hv : v ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
  have hvh : h = v^3 := (scale_cube hh).symm
  rw [hvh]; field_simp; ring

/-- For thresholds at or above the core radius, the compact perturbation preserves the clipped integral. -/
lemma common_clipped {x y h : ℝ} (hp : Parameters x y) (hh : 0 < h) (hD : x^6 ≤ h) :
    clippedCurrent (I x y) h = clippedCurrent zeroCurrent h := by
  let f : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (clippedInv h)
    ((continuous_const.max continuous_abs).inv₀ (fun w => (hh.trans_le (le_max_left _ _)).ne'))
    h⁻¹ (fun w => by rw [Real.norm_of_nonneg (clippedInv_nonneg _ _)]; exact clippedInv_le hh w)
  have H := integral_core_comparison (M := 0) hp f (fun w hw => by
    change ‖(max h |w|)⁻¹-(max h |(0:ℝ)|)⁻¹‖ ≤ 0
    simp [max_eq_left ((abs_le.mpr hw).trans hD),max_eq_left hh.le])
  change (∫ w, f w ∂I x y) = ∫ w, f w ∂zeroCurrent
  apply sub_eq_zero.mp
  simpa using H

lemma common_psi {x y h : ℝ} (hp : Parameters x y) (hD : x^6 ≤ h) :
    psi (I x y) h = psi zeroCurrent h := by
  let Q := Icc (-h) h
  have hs : (Icc (-(x^6)) (x^6)) ⊆ Q := Icc_subset_Icc (by linarith) hD
  have hc := measure_add_measure_compl (μ := core x y) (s := Q) measurableSet_Icc
  have hz := measure_add_measure_compl (μ := zeroCore x) (s := Q) measurableSet_Icc
  rw [measure_mono_null (compl_subset_compl.mpr hs) (core_supported hp),add_zero,core_univ hp] at hc
  rw [measure_mono_null (compl_subset_compl.mpr hs) (zeroCore_supported x),add_zero,zeroCore_univ hp.x_pos] at hz
  unfold psi
  rw [I_decomp,zero_decomp hp.x_pos.le hp.x_le,Measure.add_apply,Measure.add_apply,
    show core x y (Icc (-h) h) = zeroCore x (Icc (-h) h) from hc.trans hz.symm]

private lemma large_scale_bounds {μ : Measure ℝ} [IsFiniteMeasure μ] {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hψ : psi μ h = psi zeroCurrent h) (hΛ : clippedCurrent μ h = clippedCurrent zeroCurrent h)
    (hd : density (2/3) h 1 ≤ μ) :
    (3/5 ≤ psi μ h ∨ 11/5 ≤ rbar μ h*Real.sqrt (psi μ h)) ∧
    min (3*h^(-(1/3:ℝ))) ((3/2)/h) ≤ clippedCurrent μ h := by
  let v := h^(1/3:ℝ)
  have hv : 0 < v := Real.rpow_pos_of_pos hh _
  have hv1 : v ≤ 1 := Real.rpow_le_one hh.le hh1 (by norm_num)
  have hcube : v^3 = h := scale_cube hh
  have hψ' : psi μ h = 2*v^2 := by
    rw [hψ,psi,zeroCurrent_ball hh hh1,ENNReal.toReal_ofReal (by positivity),scale_sq hh]
  have hr := rbar_density_lower (by norm_num : (0:ℝ) ≤ 2/3) hh le_rfl hh1 hd
  rw [Real.rpow_neg hh.le,Real.one_rpow] at hr
  change 6*(2/3:ℝ)*(v⁻¹-1) ≤ rbar μ h at hr
  have hΛ' := scalar_zero_clipped hh hh1
  change 6/v-4 ≤ clippedCurrent zeroCurrent h at hΛ'
  constructor
  · by_cases hv' : 11/20 ≤ v
    · left; rw [hψ']; nlinarith [sq_nonneg (v-11/20)]
    · right
      have hs : (7/5)*v ≤ Real.sqrt (psi μ h) := by
        apply (Real.le_sqrt (by positivity) (by rw [hψ']; positivity)).mpr
        rw [hψ']; nlinarith [sq_nonneg v]
      have hR : 0 ≤ rbar μ h := integral_nonneg (fun w => by positivity)
      have h' := mul_le_mul hr hs (by positivity) hR
      calc (11/5:ℝ) ≤ 6*(2/3:ℝ)*(v⁻¹-1)*((7/5)*v) := by
             field_simp; nlinarith
           _ ≤ _ := h'
  · rw [hΛ,Real.rpow_neg hh.le]; apply le_trans _ hΛ'
    by_cases hb : v ≤ 3/4
    · apply (min_le_left _ _).trans
      change 3*v⁻¹ ≤ 6/v-4
      field_simp; linarith
    · apply (min_le_right _ _).trans
      rw [← hcube]; field_simp
      have hh₀ : 0 ≤ (v-3/4)^2*(2*v+1) := by positivity
      nlinarith [mul_nonneg (show 0 ≤ v-3/4 by linarith) (show 0 ≤ (1-v)*(4*v+3)+3/4 by positivity [sub_nonneg.mpr hv1])]

theorem zero_regime (h : ℝ) (hh : 0 < h) :
    (3/5 ≤ psi zeroCurrent h ∨ 11/5 ≤ rbar zeroCurrent h*Real.sqrt (psi zeroCurrent h)) ∧
    min (3*h^(-(1/3:ℝ))) ((3/2)/h) ≤ clippedCurrent zeroCurrent h := by
  have : IsFiniteMeasure zeroCurrent := ⟨by rw [zeroCurrent_univ]; norm_num⟩
  by_cases hh1 : h ≤ 1
  · exact large_scale_bounds hh hh1 rfl rfl (density_mono le_rfl hh.le le_rfl)
  · have hZ : psi zeroCurrent h = 2 := by
      have hu := measure_add_measure_compl (μ := zeroCurrent) (s := Icc (-h) h) measurableSet_Icc
      rw [measure_mono_null (compl_subset_compl.mpr (Icc_subset_Icc (by linarith : -h ≤ -1) (by linarith : 1 ≤ h))) zeroCurrent_supported,
        add_zero,zeroCurrent_univ] at hu
      simp [psi,hu]
    refine ⟨Or.inl (by rw [hZ]; norm_num),(min_le_right _ _).trans (?_ : _ ≤ (zeroCurrent (Icc (-h) h)).toReal / h) |>.trans (mass_div_le_clippedCurrent _ hh)⟩
    change _ ≤ psi zeroCurrent h / h; rw [hZ]; gcongr; norm_num

theorem exterior_regime {x y h : ℝ} (hp : Parameters x y) (hh : 0 < h) (he : x^6 < h) :
    (3/5 ≤ psi (I x y) h ∨ 11/5 ≤ rbar (I x y) h*Real.sqrt (psi (I x y) h)) ∧
    min (3*h^(-(1/3:ℝ))) ((3/2)/h) ≤ clippedCurrent (I x y) h := by
  have : IsFiniteMeasure (I x y) := ⟨by rw [I_univ hp]; norm_num⟩
  by_cases hh1 : h ≤ 1
  · apply large_scale_bounds hh hh1 (common_psi hp he.le) (common_clipped hp hh he.le)
    rw [I_decomp]
    exact Measure.le_add_left (density_mono le_rfl he.le le_rfl)
  · obtain ⟨hψ,hΛ⟩ := zero_regime h hh
    rw [common_clipped hp hh he.le,common_psi hp he.le]
    refine ⟨Or.inl ?_,hΛ⟩
    have hl := measure_mono (μ := zeroCurrent) (Icc_subset_Icc (by linarith : -h ≤ -1) (by linarith : 1 ≤ h))
    rw [zeroCurrent_ball (by norm_num) le_rfl] at hl
    norm_num at hl
    have : IsFiniteMeasure zeroCurrent := ⟨by rw [zeroCurrent_univ]; norm_num⟩
    have H := ENNReal.toReal_mono (measure_ne_top _ _) hl
    norm_num at H; unfold psi; linarith

end Kpz.Transport.Scalar
