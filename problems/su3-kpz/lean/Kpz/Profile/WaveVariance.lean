import Kpz.Profile.WaveResidual
import Kpz.Profile.LimitInverse

/-!
# The cut variance of the part orthogonal to initial charges

The transfer covariance at a separation m is a cosine coefficient of
the normalized wave. Summing against the charge response determines
the variance that remains after the best linear prediction. At every
finite scale its integrand is the wave times one plus the normalized
charge correlation.
-/

noncomputable section
open Real Matrix MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Nonlinear

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum Kpz.CurrentBound
open Kpz.Lax Kpz.LaxFamily

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ}

lemma chargeCos_initial (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (k : ℝ) :
    chargeCos q k 0 = 1 := by
  have : IsProbabilityMeasure (Sk q k) := (swapBond d).Sk_prob hH h0 ht k
  have he := charFun_Sk_eq hH h0 ht k 0
  rw [charFun_zero,probReal_univ,Complex.ofReal_one] at he
  exact Complex.ofReal_injective (he.symm.trans Complex.ofReal_one.symm)

lemma cut_cosine (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0)
    (ht : trace q = 0) {N : ℝ} (hn : 0 < N) (m : ℤ) :
    (⟪Nt q (N^3),Sh m (Nt q (N^3))⟫_ℂ).re =
      chi q * N^2 / π * ∫ p, cos (p/N^2*m) * wave q N p := by
  have he := inverseWave_wave hd hH h0 ht hn (m / N^2)
  have hp (p : ℝ) : (m:ℝ)/N^2*p = p/N^2*m := by ring
  simp only [inverseWave,hp,phaseMean,one_mul,zero_mul,
    div_self (pow_ne_zero 2 hn.ne')] at he
  have hm := cutCov_fourier hd hH h0 ht (N^3) m
  have hi :
      (∫ k, (1-cos (m*k)*chargeCos q k (N^3)) / Dk k^2 ∂brillouin) -
      (∫ k, (1-cos (m*k)*chargeCos q k 0) / Dk k^2 ∂brillouin) =
        cutCov q (N^3) m / 2 := by
    rw [← hm,← integral_sub (phase_integrable hd hH h0 ht m (N^3))
      (phase_integrable hd hH h0 ht m 0),← integral_div]
    refine integral_congr_ae (.of_forall fun k => ?_)
    dsimp only
    rw [chargeCos_initial hH h0 ht,cutDensity]
    ring
  rw [← sub_div,hi,cutCov] at he
  have hχ := chi_pos hH h0
  generalize (∫ p, cos (p/N^2*m) * wave q N p) = J at he ⊢
  field_simp at he ⊢
  linarith

def sampled (q : Matrix (Fin d) (Fin d) ℂ) (N p : ℝ) : ℝ :=
  chargeCos q (p/N^2) (N^3)

lemma sampled_continuous (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0)
    (ht : trace q = 0) (N : ℝ) : Continuous (sampled q N) :=
  (chargeCos_continuous hd hH h0 ht (N^3)).comp (continuous_id.div_const _)

lemma sampled_bound (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0)
    (ht : trace q = 0) (N p : ℝ) : |sampled q N p| ≤ 1 :=
  chargeCos_bounds hd hH h0 ht _ _

private lemma folded_integral (hH : qᴴ = q) (h0 : q ≠ 0)
    (ht : trace q = 0) {N : ℝ} :
    (∫ p, sampled q N p * wave q N p) =
      ∑' m : ℤ, ct q (N^3) m * ∫ p, cos (p/N^2*m) * wave q N p := by
  let f (m : ℤ) (p : ℝ) := ct q (N^3) m * (cos (p/N^2*m) * wave q N p)
  have hi := wave_integrable hH h0 ht N
  have hf (m : ℤ) : Integrable (f m) :=
    (hi.bdd_mul (c := 1) (by fun_prop : AEStronglyMeasurable
      (fun p : ℝ => cos (p/N^2*m)) volume)
      (.of_forall fun p => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)).const_mul _
  have hs : Summable (fun m => ∫ p, ‖f m p‖) := by
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun p => norm_nonneg _) ?_
      ((summable_response hH h0 ht (N^3)).abs.mul_right (∫ p, ‖wave q N p‖))
    · intro m
      rw [← integral_const_mul]
      refine integral_mono (hf m).norm (hi.norm.const_mul _) fun p => ?_
      unfold f
      rw [norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _)
        (abs_cos_le_one _)) (abs_nonneg _)
  have he (p : ℝ) : sampled q N p * wave q N p = ∑' m, f m p := by
    rw [sampled,chargeCos,← tsum_mul_right]
    refine tsum_congr fun m => ?_
    unfold f
    ring
  simp_rw [he]
  rw [← integral_tsum_of_summable_integral_norm hf hs]
  refine tsum_congr fun m => ?_
  unfold f
  rw [integral_const_mul]

lemma convolution_wave (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0)
    (ht : trace q = 0) {N : ℝ} (hn : 0 < N) :
    (⟪Nt q (N^3),convolution d (ct q (N^3)) (Nt q (N^3))⟫_ℂ).re =
      chi q * N^2 / π * ∫ p, sampled q N p * wave q N p := by
  have hs := summable_response hH h0 ht (N^3)
  have he := (summable_convolution hs (Nt q (N^3))).hasSum
  have hi := (innerSL ℂ (Nt q (N^3))).hasSum he
  have hr := Complex.reCLM.hasSum hi
  rw [convolution_apply hs,folded_integral hH h0 ht,← tsum_mul_left]
  refine hr.tsum_eq.symm.trans (tsum_congr fun m => ?_)
  rw [innerSL_apply_apply,inner_smul_right,Complex.reCLM_apply,Complex.re_ofReal_mul,
      cut_cosine hd hH h0 ht hn m]
  ring

def combined (f g : ℝ → ℝ) (p : ℝ) : ℝ := (1 + f p)*g p

lemma integrable_combined {f g : ℝ → ℝ} (hf : Continuous f)
    (hb : ∀ p, |f p| ≤ 1) (hg : Integrable g) : Integrable (combined f g) :=
  hg.bdd_mul (c := 2) (show AEStronglyMeasurable (fun p => 1+f p) volume by fun_prop)
    (.of_forall fun p => by
      rw [Real.norm_eq_abs]
      exact (abs_add_le _ _).trans (by linarith [abs_one (α := ℝ),hb p]))

lemma norm_wave (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0)
    (ht : trace q = 0) {N : ℝ} (hn : 0 < N) :
    ‖Nt q (N^3)‖^2 = chi q * N^2 / π * ∫ p, wave q N p := by
  have he := cut_cosine hd hH h0 ht hn 0
  rw [Sh_zero,show (⟪Nt q (N^3),Nt q (N^3)⟫_ℂ).re =
    ‖Nt q (N^3)‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) _] at he
  simpa only [Int.cast_zero,mul_zero,cos_zero,one_mul] using he

theorem residual_wave (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0)
    (ht : trace q = 0) {N : ℝ} (hn : 0 < N) :
    2*‖Nt q (N^3) - projection d (Nt q (N^3))‖^2 =
      chi q * N^2 / π * ∫ p, combined (sampled q N) (wave q N) p := by
  have hi := wave_integrable hH h0 ht N
  have hj : Integrable (fun p => sampled q N p * wave q N p) :=
    hi.bdd_mul (c := 1) (sampled_continuous hd hH h0 ht N).aestronglyMeasurable
      (.of_forall fun p => by rw [Real.norm_eq_abs]; exact sampled_bound hd hH h0 ht _ _)
  rw [residual_norm hd hH h0 ht,norm_wave hd hH h0 ht hn,
    convolution_wave hd hH h0 ht hn,← mul_add,← integral_add hi hj]
  simp only [combined,add_mul,one_mul]

theorem residual_fraction (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0)
    (ht : trace q = 0) {N : ℝ} (hn : 0 < N) :
    ‖Nt q (N^3) - projection d (Nt q (N^3))‖^2 / ‖Nt q (N^3)‖^2 =
      (∫ p, combined (sampled q N) (wave q N) p) / (2*∫ p, wave q N p) := by
  have hχ := chi_pos hH h0
  have hc : chi q * N^2 / π ≠ 0 := by positivity
  rw [← mul_div_mul_left _ _ (two_ne_zero (α := ℝ)),residual_wave hd hH h0 ht hn,
    norm_wave hd hH h0 ht hn,mul_left_comm (2:ℝ),mul_div_mul_left _ _ hc]

end Kpz.Profile.Nonlinear
