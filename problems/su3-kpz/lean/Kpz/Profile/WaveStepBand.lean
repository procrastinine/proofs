module

public import Kpz.Profile.WaveStepPlancherel

/-!
# The inverse transform of a bounded frequency band

A band of width at most 2L and height at most A/L has Fourier transform
bounded by 2A pointwise. Plancherel bounds the square integral by
2A²/L, giving an estimate in every finite Lʳ with r at least two.
-/

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory FourierTransform SchwartzMap
open scoped Topology ENNReal ContDiff

namespace Kpz.Profile.Step

variable {A L r : ℝ}

lemma interpolation (hr : 2 ≤ r) (hL : 0 < L) (hA : 0 < A) (u : Signal)
    (hb : ∀ᵐ x, ‖u x‖ ≤ A) (hs : ‖u‖^2 ≤ A^2/L) :
    eLpNorm (⇑u) (ENNReal.ofReal r) volume ≤ ENNReal.ofReal (A * L^(-r⁻¹)) := by
  have hr' : 0 < r := by linarith
  have hr₀ : ENNReal.ofReal r ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hr'
  have hu := (Lp.memLp u).aestronglyMeasurable
  have hi := (square_integrable u).const_mul (A^(r-2))
  have hle : ∀ᵐ x, ‖u x‖^r ≤ A^(r-2) * ‖u x‖^2 := by
    filter_upwards [hb] with x hx
    have he : ‖u x‖^r = ‖u x‖^(r-2)*‖u x‖^2 := by
      rw [← Real.rpow_two,← Real.rpow_add_of_nonneg (norm_nonneg _)
        (sub_nonneg.mpr hr) (by norm_num),sub_add_cancel]
    rw [he]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hx
      (sub_nonneg.mpr hr)) (sq_nonneg _)
  have hj : Integrable fun x => ‖u x‖^r := by
    refine hi.mono' (by fun_prop) ?_
    exact hle.mono fun x hx => by
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖u x‖^r)]
      exact hx
  have hm : MemLp (⇑u) (ENNReal.ofReal r) volume := by
    rw [← integrable_norm_rpow_iff hu hr₀ ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hr'.le]
    exact hj
  have ht : (∫ x, ‖u x‖^r) ≤ A^r/L := by
    refine (integral_mono_ae hj hi hle).trans ?_
    rw [integral_const_mul,← norm_square]
    refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ A^(r-2))).trans_eq ?_
    rw [← mul_div_assoc,← Real.rpow_two,← Real.rpow_add hA,sub_add_cancel]
  rw [hm.eLpNorm_eq_integral_rpow_norm hr₀ ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hr'.le]
  apply ENNReal.ofReal_le_ofReal
  refine (Real.rpow_le_rpow (integral_nonneg (fun _ => by positivity)) ht
    (inv_nonneg.mpr hr'.le)).trans_eq ?_
  rw [Real.div_rpow (by positivity) hL.le,← Real.rpow_mul hA.le,mul_inv_cancel₀ hr'.ne',
    Real.rpow_one,Real.rpow_neg hL.le,div_eq_mul_inv]

def bandBound (A L x : ℝ) : ℝ :=
  (Icc (-L) L).indicator (fun _ => A/L) x

lemma bandBound_integrable (A L : ℝ) : Integrable (bandBound A L) :=
  (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (s := Icc (-L) L) (C := A/L) (by simp))

lemma bandBound_integral (A : ℝ) (hL : 0 < L) :
    (∫ x, bandBound A L x) = 2*A := by
  rw [show bandBound A L = (Icc (-L) L).indicator (fun _ => A/L) from rfl,
    integral_indicator_const _ measurableSet_Icc,volume_real_Icc,
    max_eq_left (by linarith : 0 ≤ L - -L),smul_eq_mul]
  field_simp
  ring

theorem band_norm (hr : 2 ≤ r) (hL : 0 < L) (hA : 0 < A) (u : Signal)
    (hb : ∀ᵐ x, ‖u x‖ ≤ bandBound A L x) :
    eLpNorm (⇑(𝓕 u : Signal)) (ENNReal.ofReal r) volume ≤
      ENNReal.ofReal (2*A * L^(-r⁻¹)) := by
  have hu := (bandBound_integrable A L).mono' (Lp.memLp u).aestronglyMeasurable hb
  have ht : ⇑(𝓕 u : Signal) =ᵐ[volume] 𝓕 (⇑u) := by
    have he := transform hu (Lp.memLp u)
    rwa [Lp.toLp_coeFn] at he
  have hi := (integral_mono_ae hu.norm (bandBound_integrable A L) hb).trans_eq
    (bandBound_integral A hL)
  refine interpolation hr hL (show 0 < 2*A by positivity) (𝓕 u) ?_ ?_
  · filter_upwards [ht] with x hx
    rw [hx]
    exact (Real.norm_fourier_le_integral_norm _ _).trans hi
  rw [Lp.norm_fourier_eq,norm_square]
  have hm : ∀ᵐ x, ‖u x‖^2 ≤ A/L * ‖u x‖ := by
    filter_upwards [hb] with x hx
    rw [sq]
    refine mul_le_mul_of_nonneg_right (hx.trans ?_) (norm_nonneg _)
    unfold bandBound
    by_cases hx : x ∈ Icc (-L) L
    · rw [indicator_of_mem hx]
    rw [indicator_of_notMem hx]
    positivity
  refine (integral_mono_ae (square_integrable u) (hu.norm.const_mul _) hm).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ A/L)).trans ?_
  field_simp
  nlinarith

end Kpz.Profile.Step
