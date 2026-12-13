import Kpz.Profile.ScatterCdfSpatial
import Kpz.Profile.ScatterCdfHolder
import Kpz.Profile.ScatterCdfInversion
import Kpz.Profile.WaveStepObservation

/-!
# The centre value and the shrinking spatial average

Absolute integrability of the limiting characteristic function
rules out an atom at zero and ensures the inverse moment in the
centre formula is finite. The spatial and temporal estimates for
the charge step then imply a uniform error bound for the microscopic
shrinking averages.
-/

noncomputable section
open Matrix Real MeasureTheory Filter Set
open scoped Topology ENNReal
namespace Kpz.Profile.Step
open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ : ProbabilityMeasure ℝ} {δ : ℝ}

theorem density_centre (H : StrongLimit q G)
    (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ)
    (hF : IntegrableOn (frequencyResponse G) (Ioi 0)) :
    Cosine.density (response G) 0 = centreValue μ ∧ 0 < centreValue μ := by
  have hw := (Cosine.weighted_iff G).mpr hF
  have hi := Cosine.integrable_of_weighted H.response_continuous hw
  obtain ⟨_,_,_,hn,_,_,_⟩ := H.frequency_density hd hq h₀ ht hμ hF
  let : NullSingletonClass (μ : Measure ℝ) := hn
  have hj : Integrable (fun ω => (radius ω)⁻¹) (μ : Measure ℝ) := by
    have hu := H.frequency_negative_moment hd hq h₀ ht hμ hF
      (by norm_num : (-1:ℝ) < -(2/3)) (by norm_num)
    simpa only [Real.rpow_neg (abs_nonneg _),radius] using hu
  obtain ⟨he,hp⟩ := centre μ (measure_singleton 0) hj
  have ha := H.even hd hq h₀ ht
  have hg := H.integrable hd hq h₀ ht
  have hs (x : ℝ) (hx : 0 < x) : Cosine.slope (response G) x = 1-2*profile μ x :=
    (variance_slope H.continuous ha hg hi x).unique (variance_deriv H.continuous ha hg hμ hx)
  have hz : Cosine.slope (response G) 0 = 0 := by simp [Cosine.slope]
  have hh := ((Cosine.slope_derivative H.response_continuous hi 0).tendsto_slope_zero_right).div_const 2
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh
  refine ⟨tendsto_nhds_unique (hh.congr' ?_) he,hp⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [zero_add,hs x hx,hz,sub_zero,smul_eq_mul]
  ring

private lemma local_scale (δ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    (√((aperture (δ/8) t)^3 * |t|^(δ/2)))⁻¹ = |t|^(-(δ/16)) ∧
      √(2 * aperture (δ/8) t) = √2 * |t|^(-(δ/16)) := by
  have hp := abs_pos.mpr ht
  simp only [aperture]
  constructor
  · rw [←Real.rpow_mul_natCast hp.le,←Real.rpow_add hp,Real.sqrt_eq_rpow,←Real.rpow_mul hp.le,
      Real.rpow_neg hp.le]
    congr 2
    push_cast
    ring
  rw [Real.sqrt_mul (by norm_num),Real.sqrt_eq_rpow (|t|^_),←Real.rpow_mul hp.le]
  congr 2
  ring

theorem Convergence.spatial_rate (hδ : Convergence q (profile μ) δ)
    (H : StrongLimit q G)
    (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ)
    (hF : IntegrableOn (frequencyResponse G) (Ioi 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, t ≠ 0 → ∀ x : ℝ,
      |localAverage q t (aperture (δ/8) t) x - Cosine.density (response G) x| ≤
        C*|t|^(-(δ/16)) := by
  obtain ⟨C,hC,he⟩ := hδ.local_rate H hd hq h₀ ht hμ
  have hw := (Cosine.weighted_iff G).mpr hF
  have hi := Cosine.integrable_of_weighted H.response_continuous hw
  have hb := Cosine.halfBound_nonneg (response G)
  refine ⟨C+Cosine.halfBound (response G)*√2,by positivity,?_⟩
  intro t ht' x
  have ha := aperture_pos (δ/8) ht'
  obtain ⟨z,hz,hz'⟩ := expectedWindow_density H.continuous (H.even hd hq h₀ ht)
    (H.integrable hd hq h₀ ht) hi ha x
  refine (abs_sub_le _ (expectedWindow G (aperture (δ/8) t) x) _).trans ?_
  rw [add_mul,mul_assoc (Cosine.halfBound _) _ _]
  apply add_le_add
  · have h := he t ht' _ ha x
    rwa [div_eq_mul_inv C _,(local_scale δ ht').1] at h
  rw [hz',←(local_scale δ ht').2]
  exact (Cosine.density_half hi hw z x).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt hz) hb)

end Kpz.Profile.Step
