import Kpz.Profile.WaveInnovationValue
import Kpz.Profile.WaveStripKernel

/-!
# Uniform separation of the spectral denominator

The multiplier W + (1 − W)e stays a fixed distance from zero for
every unit complex e. This follows directly from the reverse triangle
inequality on the strip and does not require division by the momentum.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


def spectralW (r : ℝ) (z : ℂ) := z^2 + (r:ℂ)^2

lemma spectralW_conj (r : ℝ) (z : ℂ) : conj (spectralW r z) = spectralW r (conj z) := by
  rw [spectralW,spectralW,map_add,map_pow,map_pow,Complex.conj_ofReal]

lemma spectralW_real (r u : ℝ) : conj (spectralW r u) = spectralW r u := by
  rw [spectralW_conj,Complex.conj_ofReal]

lemma spectralW_re (r : ℝ) (z : ℂ) :
    (spectralW r z).re = z.re^2 + r^2 - z.im^2 := by
  simp only [spectralW,sq,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

lemma spectralW_norm (r : ℝ) (z : ℂ) :
    ‖spectralW r z‖ ≤ z.re^2 + r^2 + z.im^2 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  exact le_of_eq (by ring)

lemma spectralW_lower {r : ℝ} {z : ℂ} (hr : 1 ≤ r) (hz : z ∈ strip) :
    3/4 ≤ (spectralW r z).re ∧ ‖spectralW r z‖ ≤ (spectralW r z).re + 1/2 := by
  have hi : |z.im| < 1/2 := hz
  have h : z.im ^ 2 ≤ 1/4 := by
    nlinarith [sq_abs z.im,abs_nonneg z.im]
  rw [spectralW_re]
  exact ⟨by nlinarith [sq_nonneg z.re],by linarith [spectralW_norm r z]⟩

lemma spectralW_ne {r : ℝ} {z : ℂ} (hr : 1 ≤ r) (hz : z ∈ strip) :
    spectralW r z ≠ 0 := by
  intro h
  have h' := (spectralW_lower hr hz).1
  rw [h,Complex.zero_re] at h'
  norm_num at h'

lemma momentumFactor_lower {r : ℝ} {z e : ℂ} (hr : 1 ≤ r) (hz : z ∈ strip) (he : ‖e‖ = 1) :
    1 ≤ 7 * ‖momentumFactor (spectralW r z) e‖ := by
  obtain ⟨h₁,h₂⟩ := spectralW_lower hr hz
  set W := spectralW r z
  have hs : ‖W‖ ^ 2 - ‖W-1‖ ^ 2 = 2*W.re - 1 := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,Complex.normSq_sub,
      Complex.normSq_one,map_one,mul_one]
    ring
  have h₃ : 0 < ‖W‖ + ‖W-1‖ := by
    linarith [Complex.re_le_norm W,norm_nonneg (W-1)]
  have h₄ : 1 ≤ 7 * (‖W‖-‖W-1‖) := by
    apply le_of_mul_le_mul_right _ h₃
    have h := norm_sub_le W 1
    rw [norm_one] at h
    nlinarith
  have h := norm_sub_norm_le W (e*(W-1))
  rw [norm_mul,he,one_mul] at h
  rw [show momentumFactor W e = W - e*(W-1) by unfold momentumFactor; ring]
  linarith

lemma spectralW_pair {r m : ℝ} {z : ℂ} (hr : 1 ≤ r) (hm : r ≤ m) (hz : z ∈ strip) :
    ‖spectralW r (conj z) + spectralW r z - 1‖ ≤ 4 * (m + |z.re|)^2 := by
  rw [← spectralW_conj]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one]
  have hh := norm_add_le (conj (spectralW r z)) (spectralW r z)
  rw [Complex.norm_conj] at hh
  have hi : |z.im| < 1/2 := hz
  have h : z.im ^ 2 ≤ 1/4 := by nlinarith [sq_abs z.im,abs_nonneg z.im]
  nlinarith [spectralW_norm r z,sq_abs z.re,abs_nonneg z.re,
    mul_nonneg (show 0 ≤ m by linarith) (abs_nonneg z.re)]

end Kpz.Profile.Cut
