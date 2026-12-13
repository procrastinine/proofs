import Kpz.Profile.WavePhase
import Kpz.Transport.BondMarginal

/-!
# Integrating the phase error through the singular momentum weight

Compare two bounded phases after division by the squared dispersion. Near
the origin a quadratic bound absorbs the singularity. On an intermediate
interval a better quadratic bound may have a small uniform remainder.
A Cauchy kernel controls that remainder and the outer interval separately.
-/
noncomputable section
open Real Matrix MeasureTheory Filter Set
open scoped Topology
namespace Kpz.Profile

open Kpz.Fibre Kpz.Setting Kpz.Rows Kpz.Transport Kpz.ZeroMomentum

private def innerMajorant (r C k : ℝ) : ℝ :=
  {x : ℝ | |x| ≤ r}.indicator (fun _ => C) k

private def outerMajorant (r C k : ℝ) : ℝ :=
  (8*C / r^2) * (1 + (r⁻¹ * k)^2)⁻¹

private lemma inner_estimate {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C) :
    Integrable (innerMajorant r C) brillouin ∧
      (∫ k, innerMajorant r C k ∂brillouin) ≤ C*r ∧ ∀ k, 0 ≤ innerMajorant r C k := by
  have hm : MeasurableSet {k : ℝ | |k| ≤ r} :=
    measurableSet_le continuous_abs.measurable measurable_const
  refine ⟨(integrable_const C).indicator hm, ?_, fun k => ?_⟩
  · unfold innerMajorant
    rw [integral_indicator_const C hm, smul_eq_mul, mul_comm C]
    apply mul_le_mul_of_nonneg_right _ hC
    exact (brillouin_low r hr.le).trans (div_le_self hr.le (by linarith [pi_gt_three]))
  · unfold innerMajorant
    exact indicator_nonneg (fun _ _ => hC) k

private lemma outer_estimate {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C) :
    Integrable (outerMajorant r C) brillouin ∧
      (∫ k, outerMajorant r C k ∂brillouin) ≤ 4*C/r ∧ ∀ k, 0 ≤ outerMajorant r C k := by
  have hi := integrable_inv_one_add_mul_sq (inv_ne_zero hr.ne')
  refine ⟨(hi.restrict.smul_measure ENNReal.ofReal_ne_top).const_mul _, ?_,
    fun k => by unfold outerMajorant; positivity⟩
  unfold outerMajorant
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (brillouin_cauchy hr)
    (by positivity : 0 ≤ 8*C/r^2)).trans_eq ?_
  field_simp
  ring

private lemma outer_pointwise {r C k : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hk : |k| ≤ π) (hD : 0 < Dk k) (hx : r ≤ |k|) :
    C / Dk k^2 ≤ outerMajorant r C k := by
  have h₁ : |k| / 2 ≤ Dk k := by
    apply le_trans _ (Dk_ge_abs_jordan hk)
    have hp : 1/2 ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_four])
    linarith only [mul_le_mul_of_nonneg_right hp (abs_nonneg k)]
  have h₂ : r^2+k^2 ≤ 8 * (Dk k)^2 := by
    nlinarith only [sq_abs k, pow_le_pow_left₀ (by positivity) h₁ 2, pow_le_pow_left₀ hr.le hx 2]
  have hh : outerMajorant r C k = 8*C/(r^2+k^2) := by
    unfold outerMajorant
    rw [← div_eq_mul_inv, inv_mul_eq_div]
    field_simp
  rw [hh, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h₂ hC]

/-- The error in averaging two phases. The second integrand is integrable
as soon as it is measurable and the first one is integrable. -/
theorem phase_zone_error {r h A B e : ℝ} (hr : 0 < r) (hh : 0 < h)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (he : 0 ≤ e) {f g : ℝ → ℝ}
    (hf : Integrable (fun k => f k / Dk k^2) brillouin) (hg : AEMeasurable g brillouin)
    (hcost : ∀ᵐ k ∂brillouin, |f k - g k| ≤ 4 ∧ (|k| ≤ r →
      |f k - g k| ≤ A*Dk k^2 + e ∧ |f k - g k| ≤ B*Dk k^2)) :
    Integrable (fun k => g k / Dk k^2) brillouin ∧
      |(∫ k, f k / Dk k^2 ∂brillouin) - (∫ k, g k / Dk k^2 ∂brillouin)| ≤
        A*r + B*h + 4*e/h + 16/r := by
  obtain ⟨ia,ba,pa⟩ := inner_estimate hr hA
  obtain ⟨ib,bb,pb⟩ := inner_estimate hh hB
  obtain ⟨ie,be,pe⟩ := outer_estimate hh he
  obtain ⟨io,bo,po⟩ := outer_estimate hr (by norm_num : (0:ℝ) ≤ 4)
  let F := fun k => f k / Dk k^2 - g k / Dk k^2
  let G := fun k => innerMajorant r A k + innerMajorant h B k +
    outerMajorant h e k + outerMajorant r 4 k
  have hi : Integrable G brillouin := ((ia.add ib).add ie).add io
  have hd : ∀ᵐ k ∂brillouin, ‖F k‖ ≤ G k := by
    filter_upwards [ae_brillouin,ae_brillouin_Dk,hcost] with k hk hD hc
    unfold F G
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos (sq_pos_of_pos hD)]
    rcases le_or_gt |k| r with hk₁|hk₁
    · obtain ⟨hc₁,hc₂⟩ := hc.2 hk₁
      rcases le_or_gt |k| h with hk₂|hk₂
      · have hi' : innerMajorant h B k = B := indicator_of_mem hk₂ _
        have ht := (div_le_iff₀ (sq_pos_of_pos hD)).mpr hc₂
        linarith only [ht,hi',pa k,pe k,po k]
      · have hi' : innerMajorant r A k = A := indicator_of_mem hk₁ _
        have ht := div_le_div_of_nonneg_right hc₁ (sq_nonneg (Dk k))
        rw [add_div, mul_div_cancel_right₀ _ (by positivity)] at ht
        linarith only [ht,hi',pb k,po k,outer_pointwise hh he hk.2 hD hk₂.le]
    · have ht := (div_le_div_of_nonneg_right hc.1 (sq_nonneg (Dk k))).trans
        (outer_pointwise hr (by norm_num) hk.2 hD hk₁.le)
      linarith only [ht,pa k,pb k,pe k]
  have hg' : AEMeasurable (fun k => g k / Dk k^2) brillouin :=
    hg.div (Dk_continuous.measurable.pow_const 2).aemeasurable
  have hF : Integrable F brillouin := hi.mono'
    (hf.aestronglyMeasurable.sub hg'.aestronglyMeasurable) hd
  have hi' : Integrable (fun k => g k / Dk k^2) brillouin := by
    convert hf.sub hF using 1
    ext k
    simp only [Pi.sub_apply, F, sub_sub_cancel]
  refine ⟨hi',?_⟩
  rw [← integral_sub hf hi', ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi hd).trans ?_
  unfold G
  rw [integral_add (f := fun k => innerMajorant r A k + innerMajorant h B k +
      outerMajorant h e k) ((ia.add ib).add ie) io,
    integral_add (f := fun k => innerMajorant r A k + innerMajorant h B k) (ia.add ib) ie,
    integral_add ia ib]
  linarith only [ba,bb,be,bo]

/-- At the physical scaling the inner interval of radius N^(-12) and
the residual error on its complement are both smaller than the outer
error. The remaining terms are the ones balanced in the scale comparison. -/
theorem scaled_zone_error {N K ε F : ℝ} (hn : 1 ≤ N) (hK : 1 ≤ K)
    (hK' : K ≤ N^(1/10:ℝ)) (hε : 0 < ε) (hF : 1 ≤ F)
    {f g : ℝ → ℝ} (hf : Integrable (fun k => f k / Dk k^2) brillouin)
    (hg : AEMeasurable g brillouin)
    (hcost : ∀ᵐ k ∂brillouin, |f k - g k| ≤ 4 ∧ (|k| ≤ K/N^2 →
      |f k - g k| ≤ F*N^4*ε*log (2*N)^7*Dk k^2 + F/N^27 ∧
      |f k - g k| ≤ F*N^6*Dk k^2)) :
    |(∫ k, f k / Dk k^2 ∂brillouin)/N^2 - (∫ k, g k / Dk k^2 ∂brillouin)/N^2| ≤
      21*F*(K⁻¹ + K*ε*log (2*N)^7) := by
  have hN := zero_lt_one.trans_le hn
  have hK₀ := zero_lt_one.trans_le hK
  have hF₀ := zero_lt_one.trans_le hF
  have hl := log_pos (show 1 < 2*N by linarith)
  have hz := (phase_zone_error (r := K/N^2) (h := 1/N^12) (A := F*N^4*ε*log (2*N)^7)
    (B := F*N^6) (e := F/N^27) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) hf hg hcost).2
  rw [← sub_div, abs_div, abs_of_pos (sq_pos_of_pos hN)]
  refine (div_le_div_of_nonneg_right hz (sq_nonneg N)).trans ?_
  calc
    _ = F*(K*ε*log (2*N)^7) + F/N^8 + 4*F/N^17 + 16/K := by field_simp
    _ ≤ F*(K*ε*log (2*N)^7) + F/K + 4*F/K + 16*F/K := by
      have he (n : ℕ) (hh : 1 ≤ n) : K ≤ N^n := by
        rw [← Real.rpow_natCast N n]
        exact hK'.trans (Real.rpow_le_rpow_of_exponent_le hn
          (by linarith [show (1:ℝ) ≤ n by exact_mod_cast hh]))
      have h₈ := he 8 (by norm_num)
      have h₁₇ := he 17 (by norm_num)
      have h₁₆ : 16 ≤ 16*F := by linarith
      gcongr
    _ ≤ _ := by
      simp only [div_eq_mul_inv]
      linarith only [show 0 ≤ F*(K*ε*log (2*N)^7) by positivity]

end Kpz.Profile
