import Kpz.Transport.ScalarModel

/-! # Local and common parts of the scalar current measures -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Kpz.Transport.Scalar

lemma band_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (p : ℝ) :
    band p a b + band p b c = band p a c := by
  rw [band,band,band, ← withDensity_add_measure, ← Measure.restrict_union
    (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc, Ioc_union_Ioc_eq_Ioc hab hbc]

lemma band_le_on_ball {a b v : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) (p : ℝ) :
    band p a b (Icc (-v) v) ≤ band p 0 v univ := by
  rw [band, band, withDensity_apply _ measurableSet_Icc, withDensity_apply _ .univ,
    setLIntegral_univ, Measure.restrict_restrict measurableSet_Icc]
  apply lintegral_mono_set
  intro x hx
  exact ⟨lt_of_le_of_lt ha hx.2.1, hx.1.2⟩

lemma ball_preimage_neg (v : ℝ) : (fun x : ℝ => -x) ⁻¹' Icc (-v) v = Icc (-v) v := by
  ext x; simp only [mem_preimage,mem_Icc]; constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

lemma symm_add (μ ν : Measure ℝ) : symm (μ + ν) = symm μ + symm ν := by
  rw [symm,symm,symm,Measure.map_add _ _ (by fun_prop)]; abel

def core (x y : ℝ) := symm (ENNReal.ofReal (beta x y / 2) • Measure.dirac (x^9/y^3) +
  ENNReal.ofReal (128 * (y^3)^3 * x^6) • Measure.dirac (16*x^9*(y^3)^3) +
  ENNReal.ofReal (amplitude x y) • band (-(1/3 : ℝ)) (x^9*y^3) (x^6))

def outer (x : ℝ) := symm (ENNReal.ofReal (2/3) • band (-(1/3 : ℝ)) (x^6) 1)
def zeroCore (x : ℝ) := symm (ENNReal.ofReal (2/3) • band (-(1/3 : ℝ)) 0 (x^6))

lemma I_decomp (x y : ℝ) : I x y = core x y + outer x :=
  symm_add _ _

lemma zero_decomp {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : zeroCurrent = zeroCore x + outer x := by
  rw [zeroCurrent, ← band_add (show 0 ≤ x^6 by positivity) (pow_le_one₀ hx hx1),
    smul_add, symm_add]; rfl

lemma zeroCurrent_univ : zeroCurrent univ = 2 := by
  rw [zeroCurrent,symm_apply _ MeasurableSet.univ, preimage_univ, Measure.smul_apply,
    band_univ (by norm_num) (by norm_num) (Or.inl (by norm_num))]
  norm_num
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2/3)]
  norm_num

lemma zeroCore_univ {x : ℝ} (hx : 0 < x) :
    zeroCore x univ = ENNReal.ofReal (2*x^4) := by
  rw [zeroCore,symm_apply _ MeasurableSet.univ, preimage_univ, Measure.smul_apply,
    band_univ le_rfl (by positivity) (Or.inl (by norm_num))]
  norm_num only [show -(1/3:ℝ)+1 = 2/3 by norm_num, Real.zero_rpow (by norm_num : (2/3 : ℝ) ≠ 0), sub_zero,
    smul_eq_mul, ← Real.rpow_natCast_mul hx.le, show (6:ℝ)*(2/3)=4 by norm_num, Real.rpow_ofNat]
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2/3)]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

lemma core_univ {x y : ℝ} (h : Parameters x y) : core x y univ = ENNReal.ofReal (2*x^4) := by
  have hI := I_univ h
  have h0 := zeroCurrent_univ
  rw [I_decomp,Measure.add_apply] at hI
  rw [zero_decomp h.x_pos.le h.x_le,Measure.add_apply] at h0
  rw [← zeroCore_univ h.x_pos]
  refine ENNReal.add_left_inj (a := outer x univ) ?_ |>.mp (hI.trans h0.symm)
  exact ne_of_lt ((le_add_self : outer x univ ≤ core x y univ + outer x univ).trans_lt (hI ▸ by norm_num))

lemma core_supported {x y : ℝ} (h : Parameters x y) : core x y (Icc (-(x^6)) (x^6))ᶜ = 0 := by
  have hx := h.x_pos; have hy := h.y_pos
  have H : (fun z : ℝ => -z) ⁻¹' (Icc (-(x^6)) (x^6))ᶜ = (Icc (-(x^6)) (x^6))ᶜ := by
    rw [preimage_compl, ball_preimage_neg]
  have hf : 16*x^9*(y^3)^3 ≤ x^6 := by
    nlinarith [mul_nonneg (show 0 ≤ x^6 by positivity) (sub_nonneg.mpr h.fast_small)]
  have hs : x^9/y^3 ≤ x^6 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h3 : 1 ≤ y^3 := one_le_pow₀ h.y_ge
    exact (pow_le_pow_of_le_one hx.le h.x_le (by norm_num : 6 ≤ 9)).trans
      (le_mul_of_one_le_right (by positivity) h3)
  have hm (p : ℝ) : band p (x^9*y^3) (x^6) (Icc (-(x^6)) (x^6))ᶜ = 0 := by
    apply band_null_of_disjoint
    refine Set.disjoint_left.mpr fun z hz hz' => hz ⟨?_,hz'.2⟩
    linarith [hz'.1,show 0 ≤ x^9*y^3 by positivity,show 0 ≤ x^6 by positivity]
  have hs' : x^9/y^3 ∈ Icc (-(x^6)) (x^6) := ⟨by linarith [show 0 ≤ x^9/y^3 by positivity,show 0 ≤ x^6 by positivity],hs⟩
  have hf' : 16*x^9*(y^3)^3 ∈ Icc (-(x^6)) (x^6) := ⟨by linarith [show 0 ≤ 16*x^9*(y^3)^3 by positivity,show 0 ≤ x^6 by positivity],hf⟩
  rw [core,symm_apply _ measurableSet_Icc.compl,H]
  simp [hm, Measure.dirac_apply', measurableSet_Icc.compl, hs', hf']

end Kpz.Transport.Scalar
