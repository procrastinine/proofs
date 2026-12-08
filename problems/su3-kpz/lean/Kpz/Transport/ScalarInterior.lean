import Kpz.Transport.ScalarBands

/-! # Contributions from the moving atoms and the intermediate power-law band -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Kpz.Transport.Scalar

theorem atom_regime {x y h : ℝ} (hp : Parameters x y) (hh : 0 < h)
    (hf : h ≤ 16*x^9*(y^3)^3) :
    16/x^3 ≤ rbar (I x y) h ∧ 16/x^3 ≤ clippedCurrent (I x y) h := by
  have hx := hp.x_pos; have hy := hp.y_pos
  let w := 16*x^9*(y^3)^3
  let m := 128*(y^3)^3*x^6
  let μ := symm (ENNReal.ofReal m • Measure.dirac w)
  have : IsFiniteMeasure (I x y) := ⟨by rw [I_univ hp]; norm_num⟩
  have hm : μ ≤ I x y := by
    apply symm_mono
    exact Measure.le_add_right (Measure.le_add_right (Measure.le_add_left le_rfl))
  let T := {z : ℝ | h ≤ |z|}
  have hT : MeasurableSet T := measurableSet_le measurable_const measurable_abs
  have hw : 0 < w := by dsimp [w]; positivity
  have hwT : w ∈ T := by change h ≤ |w|; rwa [abs_of_pos hw]
  have hmap : (fun z : ℝ => -z) ⁻¹' Tᶜ = Tᶜ := by ext z; simp [T]
  have hs : μ Tᶜ = 0 := by
    rw [show μ = symm _ from rfl,symm_apply _ hT.compl,hmap]
    simp [Measure.dirac_apply' _ hT.compl,hwT]
  have hr : μ.restrict T = μ := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hs)
  have he : moment (-1) μ = ENNReal.ofReal (16/x^3) := by
    change moment (-1) (symm _) = _
    rw [moment_symm,moment_smul,moment_dirac,Real.rpow_neg_one,abs_of_pos hw]
    change ENNReal.ofReal 2 * (ENNReal.ofReal m * _) = _
    rw [← ENNReal.ofReal_mul (by dsimp [m]; positivity),← ENNReal.ofReal_mul (by norm_num)]
    congr 1; dsimp [w,m]; field_simp; ring
  have H : 16/x^3 ≤ rbar (I x y) h := by
    rw [rbar_moment,← ENNReal.toReal_ofReal (by positivity : 0 ≤ 16/x^3),← he]
    apply ENNReal.toReal_mono (rbar_moment_finite _ hh).ne
    rw [← hr]
    exact lintegral_mono' (Measure.restrict_mono subset_rfl hm) fun _ => le_rfl
  exact ⟨H,H.trans (tail_le_clippedCurrent _ hh)⟩

theorem middle_regime {x y h : ℝ} (hp : Parameters x y) (hx' : x^2 ≤ 1/10)
    (ha : 3/5 ≤ amplitude x y) (hf : 16*x^9*(y^3)^3 ≤ h) (hD : h ≤ x^6) :
    11/5 ≤ rbar (I x y) h * Real.sqrt (psi (I x y) h) ∧
    3*h^(-(1/3:ℝ)) ≤ clippedCurrent (I x y) h := by
  have hx := hp.x_pos; have hy := hp.y_pos
  have : IsFiniteMeasure (I x y) := ⟨by rw [I_univ hp]; norm_num⟩
  let c := x^9*y^3
  have hc : 0 < c := by dsimp [c]; positivity
  have hcy : y^3 ≤ (y^3)^3 := by rw [← pow_mul]; exact pow_le_pow_right₀ hp.y_ge (by norm_num)
  have hc8 : 8*c ≤ h := by
    dsimp [c]; nlinarith [mul_le_mul_of_nonneg_left hcy (show 0 ≤ x^9 by positivity),show 0 ≤ x^9*y^3 by positivity]
  have hch : c ≤ h := by linarith
  have hh := hc.trans_le hch
  have hh1 := hD.trans (pow_le_one₀ hx.le hp.x_le)
  have hm := density_le_I hp ha (by norm_num)
  have hψ := psi_density_lower (by norm_num : (0:ℝ) ≤ 3/5) hc.le hch le_rfl
    ((density_mono (c := 3/5) le_rfl le_rfl hh1).trans hm)
  have hR := rbar_density_lower (by norm_num : (0:ℝ) ≤ 3/5) hh le_rfl hh1
    ((density_mono (c := 3/5) le_rfl hch le_rfl).trans hm)
  let v := h^(1/3:ℝ)
  have hv : 0 < v := Real.rpow_pos_of_pos hh _
  have hc2 : c^(2/3:ℝ) ≤ v^2/4 := by
    have hm' := Real.rpow_le_rpow hc.le (show c ≤ h/8 by linarith) (by norm_num : (0:ℝ) ≤ 2/3)
    rw [Real.div_rpow hh.le (by norm_num)] at hm'
    have h8 : (8:ℝ)^(2/3:ℝ) = 4 := by
      rw [show (8:ℝ) = (2:ℝ)^3 by norm_num,← Real.rpow_natCast_mul (by norm_num)]; norm_num
    rw [h8] at hm'
    have hEq : v^2 = h^(2/3:ℝ) := by dsimp [v]; rw [← Real.rpow_mul_natCast hh.le]; norm_num
    rwa [hEq]
  have hv2 : h^(2/3:ℝ) = v^2 := by dsimp [v]; rw [← Real.rpow_mul_natCast hh.le]; norm_num
  have hv' : v ≤ 1/10 := by
    refine (Real.rpow_le_rpow hh.le hD (by norm_num : (0:ℝ) ≤ 1/3)).trans ?_
    rw [← Real.rpow_natCast_mul hx.le]; norm_num; exact hx'
  rw [hv2] at hψ
  have hS : v ≤ Real.sqrt (psi (I x y) h) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg v]
  rw [Real.rpow_neg hh.le,Real.one_rpow] at hR
  rw [Real.rpow_neg hh.le]
  change 6*(3/5:ℝ)*(v⁻¹-1) ≤ rbar (I x y) h at hR
  have h3 : 3/v ≤ rbar (I x y) h := by
    apply le_trans _ hR
    field_simp; linarith
  exact ⟨(show (11/5:ℝ) ≤ (3/v)*v by field_simp; linarith).trans (mul_le_mul h3 hS hv.le ((show 0 ≤ (3:ℝ)/v by positivity).trans h3)),
    (show 3*v⁻¹ ≤ rbar (I x y) h by simpa [div_eq_mul_inv] using h3).trans (tail_le_clippedCurrent _ hh)⟩

end Kpz.Transport.Scalar
