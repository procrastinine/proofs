import Kpz.Profile.SharpTransfer

/-!
# Current spectra and early-time spreading

The same critical power controls the charge quotient at all momenta.
The matching lower bound applies as long as the rescaled momentum is
small, including at zero where the quotient gives the second moment.
-/
noncomputable section
open Real Matrix MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Kpz.Profile
open Kpz.Setting Kpz.Rows Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {G : ℝ → ℝ}

lemma kernel_clipped {t : ℝ} (ht : 0 < t) (w : ℝ) :
    kernT t w ≤ 4*t * clippedInv t⁻¹ w := by
  rcases le_total |w| t⁻¹ with h|h
  · rw [clippedInv,max_eq_left h, inv_inv]
    exact (kernT_le t w).trans (by nlinarith [sq_nonneg t])
  · have hw := (inv_pos.mpr ht).trans_le h
    rw [clippedInv, max_eq_right h,kernT,ite_eq_right (abs_pos.mp hw),
      div_le_iff₀ (sq_pos_of_ne_zero (abs_pos.mp hw)), ← sq_abs]
    have hw' : 1 ≤ t * |w| := by simpa only [mul_comm] using (inv_le_iff_one_le_mul₀ ht).mp h
    have he : 4 * t * |w|⁻¹ * |w|^2 = 4 * (t * |w|) := by field_simp
    rw [he]
    linarith [Real.neg_one_le_cos (w*t)]

lemma kernel_integral_clipped (μ : Measure ℝ) [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t) :
    (∫ w, kernT t w ∂μ) ≤ 4*t * clippedCurrent μ t⁻¹ := by
  have hi : Integrable (kernT t) μ :=
    (integrable_const (t^2)).mono' (measurable_kernT t).aestronglyMeasurable
      (.of_forall fun w => by rw [Real.norm_of_nonneg (kernT_nonneg _ _)]; exact kernT_le _ _)
  rw [clippedCurrent,← integral_const_mul]
  exact integral_mono hi ((integrable_clippedInv μ (inv_pos.mpr ht)).const_mul _) (kernel_clipped ht)

variable {C c δ : ℝ}

theorem CurrentUpper.growth (h : CurrentUpper q C) (hc : 0 ≤ C) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) (k : ℝ) {t : ℝ} (ht' : 1 ≤ t) :
    (∫ w, kernT t w ∂Ik q k) ≤ 4*(3*C+2) * t^(4/3:ℝ) := by
  have hp := zero_lt_one.trans_le ht'
  refine (kernel_integral_clipped _ hp).trans
    ((mul_le_mul_of_nonneg_left (h.clipped hc hH h0 ht k (inv_pos.mpr hp)
      (inv_le_one_of_one_le₀ ht')) (by positivity : 0 ≤ 4*t)).trans_eq ?_)
  rw [Real.inv_rpow hp.le,div_inv_eq_mul,show (4:ℝ)/3 = 1+1/3 by norm_num,Real.rpow_add hp,
      Real.rpow_one]
  ring

theorem CurrentUpper.bounded_waves (h : CurrentUpper q C) (hc : 0 ≤ C) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) : BoundedWaves q (2*(3*C+2)) := by
  unfold BoundedWaves
  filter_upwards [eventually_ge_atTop (1:ℝ)] with N hN p
  unfold wave
  split
  · have hp := zero_lt_one.trans_le hN
    rw [currentWave,div_le_iff₀ (by positivity)]
    have hu := h.growth hc hH h0 ht (p/N^2) (one_le_pow₀ (n := 3) hN)
    rw [←Real.rpow_natCast_mul hp.le,show ((3:ℕ):ℝ)*(4/3:ℝ) = 4 by norm_num,
      Real.rpow_ofNat] at hu
    linarith
  · positivity

theorem CurrentLower.growth (h : CurrentLower q c δ) {k t : ℝ}
    (ht : 1 ≤ t) (hk : Dk k * t^(2/3:ℝ) ≤ δ) :
    11/12 * c * t^(4/3:ℝ) ≤ ∫ w, kernT t w ∂Ik q k := by
  have hp := zero_lt_one.trans_le ht
  have hd : Dk k ≤ δ * (t⁻¹)^(2/3:ℝ) := by
    rw [Real.inv_rpow hp.le,←div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact hk
  have hh := h k _ (inv_pos.mpr hp) (inv_le_one_of_one_le₀ ht) hd
  refine le_trans ?_ (kernel_controls_mass (Ik q k) hp (inv_mul_cancel₀ hp.ne').le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 11/12*t^2))
  rw [Real.inv_rpow hp.le,show (4:ℝ)/3=2-2/3 by norm_num,Real.rpow_sub hp,Real.rpow_two]
  exact le_of_eq (by ring)

theorem sharp_iff_bounded (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) :
    SharpCurrent q ↔ ∃ A > 0, BoundedWaves q A := by
  constructor
  · rintro ⟨C,_,_,hc,_,_,hu,_⟩
    exact ⟨_,by positivity,hu.bounded_waves hc.le hH h0 ht⟩
  · rintro ⟨A,ha,hw⟩
    obtain ⟨C,hc,hu⟩ := hw.current_upper ha.le hH h0 ht
    exact hu.sharp hc hd hH h0 ht

end Kpz.Profile
