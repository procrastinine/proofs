import Kpz.Profile.ScatterOpticalLocalLimit

/-!
# The integrated current spectrum at a bond

The power estimate for a closed interval uses positivity to compare
two triangular slopes on either side of the endpoints. Integrating
the limiting density yields the factor three halves.
-/
noncomputable section
open Matrix Filter Set MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile
open Kpz.Setting Kpz.Rows Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum Optical

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {G : ℝ → ℝ}

namespace Optical

private lemma local_interval_finite (h : 0 < momentCoefficient G 1) {r : ℝ} (hr : 0 < r) :
    localLimit G (Icc (-r) r) < ∞ := by
  have hp : 0 < (localLimit G).real (Icc (-r) r) := by
    rw [local_limit_interval h hr.le]
    have := localCoefficient_pos h
    positivity
  exact (ENNReal.toReal_pos_iff.mp hp).2

private lemma compare_local_interval {μ : Measure ℝ} [IsFiniteMeasure μ] {B D a : ℝ}
    (hg : 0 < momentCoefficient G 1) (hB : 0 < B) (hD : 0 < D)
    (hμ : TransformBound μ B) (hν : TransformBound (localLimit G) B)
    (ha : 0 < a) (he : TransformError μ (localLimit G) (D*a^16)) :
    |μ.real (Icc (-1) 1) - 3/2 * localCoefficient G| ≤
      (4*B + 6*localCoefficient G + 2*tentConstant*(2*B+3*D))*a := by
  let H := tentConstant*(2*B+3*D)
  have hh := tentConstant_pos
  have hH : 0 < H := by unfold H; positivity
  have hA := localCoefficient_pos hg
  have hu : μ.real (Icc (-1) 1) ≤ 2*B := by
    simpa using (measure_bound zero_lt_one (hμ.integrable _) (hμ.bound _ (by simp))).2
  rw [mul_assoc (2:ℝ) tentConstant (2*B+3*D)]
  change _ ≤ (4*B + 6*localCoefficient G + 2*H)*a
  by_cases ha' : a ≤ 1/2
  · have h1 : a ≤ 1 := by linarith
    have hh' : |a| ≤ 1 := by rwa [abs_of_pos ha]
    have ht : ∀ x, 0 ≤ x → x ≤ 2 →
        |(∫ y, tent x y ∂tilt μ a) - ∫ y, tent x y ∂tilt (localLimit G) a| ≤ H*a^4 := by
      intro x hx hx'
      have hs := shifted_tilt_bound hμ.symmetric hν.symmetric hμ.integrable hν.integrable
        hh' hx hx' (pow_pos ha 4) (pow_le_one₀ ha.le h1) hB.le hD.le
        (hμ.bound _ hh') (hν.bound _ hh')
        (fun t => by rw [←pow_mul,show (4:ℕ)*4 = 16 by rfl]; exact he t) 0
      simpa only [sub_zero,H] using hs
    have hhi := tilt_squeeze ha ha' zero_le_one (by linarith) (hμ.integrable a) (hν.integrable a)
      (measure_lt_top _ _) (local_interval_finite hg (by linarith)) ht
    have hlo := tilt_squeeze ha ha' (show 0 ≤ 1-a by linarith) (by linarith)
      (hν.integrable a) (hμ.integrable a) (local_interval_finite hg (by linarith))
      (measure_lt_top _ _) (B := H) (fun x hx hx' => by rw [abs_sub_comm]; exact ht x hx hx')
    rw [sub_add_cancel,local_limit_interval hg (by linarith)] at hlo
    rw [local_limit_interval hg (by linarith)] at hhi
    have hp : (1+a)^(4/3:ℝ) ≤ 1+3*a := by
      refine (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1+a)
        (by norm_num : (4/3:ℝ) ≤ 2)).trans ?_
      rw [Real.rpow_two]
      nlinarith
    have hm : 1-2*a ≤ (1-a)^(4/3:ℝ) := by
      refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_ge (by linarith : 0 < 1-a)
        (by linarith) (by norm_num : (4/3:ℝ) ≤ 2))
      rw [Real.rpow_two]
      nlinarith
    rw [abs_le]
    constructor
    · have hw := mul_le_mul_of_nonneg_left hm (show 0 ≤ (1-a)*(3/2*localCoefficient G) from
        mul_nonneg (by linarith) (by positivity))
      linarith [mul_pos hB ha,mul_nonneg hA.le (sq_nonneg a),mul_pos hA ha]
    · linarith [mul_le_mul_of_nonneg_left hp hA.le,mul_le_mul_of_nonneg_left hu ha.le,
        mul_pos hB ha,mul_pos hA ha]
  have hzero : 0 ≤ μ.real (Icc (-1) 1) := measureReal_nonneg
  rw [abs_le]
  constructor <;> nlinarith

end Optical

/-- Exact coefficient for the current through one bond, with a
power remainder down to zero frequency. -/
theorem StrongLimit.local_interval (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ v : ℝ, 0 < v → v ≤ 1 →
      |v^(-4/3:ℝ)*(localCurrent hH h0 ht).real (Icc (-v) v) -
        3/2 * localCoefficient G| ≤ C*v^η := by
  obtain ⟨B,D,δ,hB,hD,hδ,hj,hc⟩ := h.local_comparison hd hH h0 ht
  have hg := h.momentCoefficient_pos hd hH h0 ht
    (by norm_num : (0:ℝ) < 1) (by norm_num)
  have hA := localCoefficient_pos hg
  have hT := tentConstant_pos
  refine ⟨4*B + 6*localCoefficient G + 2*tentConstant*(2*B+3*D),
    δ/16,by positivity,by positivity,fun v hv hv' => ?_⟩
  rw [←rescaledLocal_interval hv]
  apply compare_local_interval hg hB hD (hc v hv hv').1 hj (by positivity)
  rw [←Real.rpow_mul_natCast hv.le,show δ/16*((16:ℕ):ℝ) = δ by push_cast; ring]
  exact (hc v hv hv').2

theorem StrongLimit.local_interval_limit (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) :
    0 < localCoefficient G ∧ Tendsto
      (fun v : ℝ => v^(-4/3:ℝ)*(localCurrent hH h0 ht).real (Icc (-v) v))
      (𝓝[>] 0) (𝓝 (3/2 * localCoefficient G)) := by
  obtain ⟨C,η,hC,hη,he⟩ := h.local_interval hd hH h0 ht
  have hv : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  refine ⟨localCoefficient_pos (h.momentCoefficient_pos hd hH h0 ht zero_lt_one (by norm_num)),
    tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun v : ℝ => C*v^η) ?_ ?_
  · filter_upwards [eventually_small hv] with v hv
    rw [Real.norm_eq_abs]
    exact he v hv.1 hv.2
  simpa using (power_small hv hη).const_mul C

end Kpz.Profile
