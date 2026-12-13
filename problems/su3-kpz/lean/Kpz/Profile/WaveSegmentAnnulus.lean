import Kpz.Profile.WaveSegmentRough

/-!
# Contour clearance for short independent intervals
-/

noncomputable section

open MeasureTheory Filter Real Set
open scoped Topology Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical

open Square Square.Disk Square.Disk.Table Square.Resampling

namespace Replacement

variable {L R : ℝ} {a c z : ℂ}

theorem spectral_small (_hL : 10^27 ≤ L) (ha : |a.im| ≤ thickness L) (e : Bool) :
    ‖atEdge e (spectral 1 a)‖ ≤ Real.exp (thickness L) := by
  have he : ‖spectral 1 a‖ = Real.exp (-a.im) := by
    simp [spectral, Complex.norm_exp]
  cases e
  · simpa only [atEdge,Bool.false_eq_true,↓reduceIte,he] using
      Real.exp_le_exp.mpr ((neg_le_abs a.im).trans ha)
  simp only [atEdge,↓reduceIte,norm_inv,he,← Real.exp_neg,neg_neg]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans ha)

private lemma clearance (hL : 10^27 ≤ L) (hr : Real.exp (1/(100*L)) ≤ R) :
    Real.exp (thickness L) + 1/(110*L) ≤ R := by
  have hl : 1 < L := by linarith
  have hl' : 0 < L := by linarith
  have ht : 0 ≤ thickness L := by
    have h := Real.log_pos hl
    unfold thickness
    positivity
  let b : ℂ := -((thickness L:ℝ):ℂ) * Complex.I
  have hb : |b.im| ≤ thickness L := by simp [b,abs_of_nonneg ht]
  have he := (Variation.boundary_bounds hL hb 0 hr).2
  have he' : ‖Variation.boundary 0 b‖ = Real.exp (thickness L) := by
    simp [Variation.boundary,spectral,Complex.norm_exp,b]
  rw [he',Real.exp_neg,← one_div] at he
  have hp := (Real.exp_pos _).trans_le hr
  have h₁ := (div_le_div_iff₀ hp (Real.exp_pos _)).mp he
  have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1/(110*L)))
    (Real.exp_pos (thickness L)).le
  have h₃ := mul_le_mul_of_nonneg_right (Real.one_le_exp_iff.mpr ht)
    (by positivity : 0 ≤ 1/(110*L))
  linarith only [h₁,h₂,h₃]

theorem spectral_inner (hL : 10^27 ≤ L) (ha : |a.im| ≤ thickness L) (e : Bool) :
    Annulus L (atEdge e (spectral 1 a)) ∧ ‖atEdge e (spectral 1 a)‖ ≤ 100*L := by
  have hl : 1 ≤ L := by linarith
  have hl' : 0 < L := by linarith
  have hm : Real.exp (thickness L) ≤ 2 := by
    have h := clearance (R:=Real.exp (1/(100*L))) hL le_rfl
    have ht : 1/(100*L) ≤ log 2 := by
      apply le_trans (b:=1/100) (one_div_le_one_div_of_le (by norm_num) (by linarith))
      linarith only [Real.log_two_gt_d9]
    have hh := (Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<2)).mp ht
    linarith only [h,hh,show 0 < 1/(110*L) by positivity]
  have hx := (spectral_small hL ha e).trans hm
  have hy := (spectral_small hL ha (!e)).trans hm
  have he : (atEdge e (spectral 1 a))⁻¹ = atEdge (!e) (spectral 1 a) := by
    cases e <;> simp [atEdge]
  refine ⟨⟨atEdge_ne e (spectral_ne _ _),by linarith,?_⟩,by linarith⟩
  rw [he]
  linarith

theorem radius_usable (hL : 10^27 ≤ L) (hr : Real.exp (1/(100*L)) ≤ R)
    (hc : ‖c‖ ≤ Real.exp (thickness L)) : 1 < R ∧ ‖c‖ < R := by
  have hl : 0 < L := by linarith
  exact ⟨(Real.one_lt_exp_iff.mpr (by positivity)).trans_le hr,
    hc.trans_lt ((lt_add_of_pos_right _ (by positivity : 0<1/(110*L))).trans_le
      (clearance hL hr))⟩

theorem bound_circle (hL : 10^27 ≤ L) (hr : Real.exp (1/(100*L)) ≤ R)
    (hr' : R ≤ 100*L) (hc : ‖c‖ ≤ Real.exp (thickness L)) (hz : ‖z‖ = R) :
    Annulus L z ∧ ‖Contour.subtraction c z‖ ≤ 1000000*L^2 := by
  have hl : 1 < L := by linarith
  have hl' : 0 < L := by linarith
  have hR := (radius_usable hL hr hc).1
  have hn : 0 < R := by linarith
  have hk (w : ℂ) (hw : ‖w‖ ≤ Real.exp (thickness L)) :
      ‖Contour.kernel w z‖ ≤ 11000*L^2 := by
    have hd : 1/(110*L) ≤ ‖z-w‖ := by
      linarith only [clearance hL hr,hw,hz,norm_sub_norm_le z w]
    rw [Contour.kernel,norm_div,hz]
    refine (div_le_div₀ (by positivity) hr' (by positivity) hd).trans ?_
    field_simp
    norm_num
  have h₁ : ‖(-1:ℂ)‖ ≤ Real.exp (thickness L) := by
    rw [norm_neg,norm_one,Real.one_le_exp_iff]
    have hg := Real.log_pos hl
    unfold thickness
    positivity
  refine ⟨⟨norm_pos_iff.mp (hz.symm ▸ hn),by linarith,?_⟩,?_⟩
  · rw [norm_inv,hz]
    have hi : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR.le
    linarith
  · unfold Contour.subtraction
    exact (norm_sub_le _ _).trans ((add_le_add (hk c hc) (hk _ h₁)).trans (by
      linarith only [sq_nonneg L]))

end Replacement

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical
