module

public import Quench.Response.PacketDensity

/-!
# Determination of the odd spectrum

Narrowing a normalized test in both spacetime variables makes its packet
converge to one at every spectral point. The tilted measures therefore
determine the original measure on all compact sets.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped ContDiff ENNReal

namespace Quench

def unitProbe : ℝ → ℝ :=
  (⟨1/2,1,by norm_num,by norm_num⟩ : ContDiffBump (0:ℝ)).normed volume

theorem unitProbe_smooth : ContDiff ℝ ∞ unitProbe := ContDiffBump.contDiff_normed _

theorem unitProbe_compact : HasCompactSupport unitProbe := ContDiffBump.hasCompactSupport_normed _

theorem unitProbe_support {X : ℝ} (h : X ∈ tsupport unitProbe) : |X| ≤ 1 := by
  rw [unitProbe, ContDiffBump.tsupport_normed_eq, Metric.mem_closedBall,Real.dist_eq,sub_zero] at h
  exact h

theorem unitProbe_nonneg (X : ℝ) : 0 ≤ unitProbe X := ContDiffBump.nonneg_normed _ _

theorem unitProbe_integrable : Integrable unitProbe volume := ContDiffBump.integrable_normed _

theorem unitProbe_mass : ∫ X, unitProbe X = 1 := ContDiffBump.integral_normed _

theorem packet_unitProbe_zero : packet unitProbe 0 = 1 := by
  simp [packet,wave,integral_complex_ofReal,unitProbe_mass]

theorem packet_unitProbe_norm (p : ℝ) : ‖packet unitProbe p‖ ≤ 1 := by
  rw [packet,← unitProbe_mass]
  exact norm_integral_le_of_norm_le unitProbe_integrable
    (ae_of_all _ fun X => by rw [norm_mul,norm_wave,Complex.norm_of_nonneg (unitProbe_nonneg X),one_mul])

def narrow (n X : ℝ) := n * unitProbe (n*X)

theorem narrow_smooth (n : ℝ) : ContDiff ℝ ∞ (narrow n) :=
  contDiff_const.mul (unitProbe_smooth.comp (contDiff_const.mul contDiff_id))

variable {n : ℝ} {μ σ : Measure Lab}

theorem narrow_compact (hn : 0 < n) : HasCompactSupport (narrow n) :=
  (unitProbe_compact.comp_homeomorph (Homeomorph.mulLeft₀ n hn.ne')).mul_left

theorem packet_narrow (hn : 0 < n) (p : ℝ) : packet (narrow n) p = packet unitProbe (p/n) := by
  calc
    _ = (n : ℂ) * ∫ X, wave (p/n) (n*X) * (unitProbe (n*X) : ℂ) := by
      rw [packet,← integral_const_mul]
      apply integral_congr_ae
      refine ae_of_all _ fun X => ?_
      simp only [wave,narrow]
      rw [show p/n*(n*X) = p*X by field_simp,ofReal_mul n]
      ring
    _ = _ := by
      rw [Measure.integral_comp_mul_left (fun Y => wave (p/n) Y * (unitProbe Y:ℂ)),
        abs_of_pos (inv_pos.mpr hn),real_smul,ofReal_inv,← mul_assoc,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hn.ne'),one_mul]
      rfl

theorem packet_narrow_limit (p : ℝ) :
    Tendsto (fun n => packet (narrow n) p) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℝ => p/n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  rw [← packet_unitProbe_zero]
  exact (((packet_continuous unitProbe_smooth.continuous unitProbe_compact).tendsto 0).comp ht).congr'
    ((eventually_gt_atTop 0).mono fun n hn => (packet_narrow hn p).symm)

theorem packetDensity_narrow (hn : 0 < n) (q : Lab) :
    packetDensity (narrow n) q ≤ 1 := by
  rw [packetDensity,labProduct,norm_mul,packet_narrow hn,packet_narrow hn]
  exact pow_le_one₀ (by positivity) ((mul_le_of_le_one_right (norm_nonneg _)
    (packet_unitProbe_norm _)).trans (packet_unitProbe_norm _))

theorem packetDensity_narrow_limit (q : Lab) :
    Tendsto (fun n => packetDensity (narrow n) q) atTop (𝓝 1) := by
  simpa only [labProduct,packetDensity,one_mul,norm_one,one_pow] using
    ((packet_narrow_limit q.1).mul (packet_narrow_limit (-q.2))).norm.pow 2

theorem density_narrow_limit {g : Lab → ℝ} (hg : Integrable g μ) :
    Tendsto (fun n => ∫ q, g q ∂μ.withDensity (fun q => ENNReal.ofReal (packetDensity (narrow n) q)))
      atTop (𝓝 (∫ q, g q ∂μ)) := by
  have hc (n : ℝ) (hn : 0 < n) :=
    packetDensity_continuous (narrow_smooth n).continuous (narrow_compact hn)
  have h : Tendsto (fun n => ∫ q, packetDensity (narrow n) q * g q ∂μ) atTop
      (𝓝 (∫ q, g q ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun q => ‖g q‖)
      ((eventually_gt_atTop 0).mono fun n hn => (hc n hn).aestronglyMeasurable.mul
        hg.aestronglyMeasurable) ?_ hg.norm (ae_of_all _ fun q => ?_)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      refine ae_of_all _ fun q => ?_
      rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ packetDensity (narrow n) q from sq_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (packetDensity_narrow hn q)
    · simpa only [one_mul] using (packetDensity_narrow_limit q).mul_const (g q)
  refine h.congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)
  dsimp only
  rw [integral_withDensity_eq_integral_toReal_smul (hc n hn).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hp (q : Lab) : 0 ≤ packetDensity (narrow n) q := sq_nonneg _
  simp only [ENNReal.toReal_ofReal (hp _), smul_eq_mul]

theorem EqualPackets.ext (h : EqualPackets μ σ)
    (hi : Integrable windowWeight μ) (hj : Integrable windowWeight σ) : μ = σ := by
  have := windowWeight_positive.finiteOnCompacts hi
  have := windowWeight_positive.finiteOnCompacts hj
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro g
  have hu := density_narrow_limit (μ := μ) (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport)
  have hv := density_narrow_limit (μ := σ) (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport)
  refine tendsto_nhds_unique_of_eventuallyEq hu hv ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [h.density hi hj (narrow_smooth n) (narrow_compact hn)]

/-- The full signed-time and momentum data determine the odd spectrum.
A possible even spectral component is invisible to every commutator. -/
theorem SameWindows.odd (h : SameWindows μ σ) (hi : Integrable windowWeight μ)
    (hj : Integrable windowWeight σ) : μ + σ.map Neg.neg = σ + μ.map Neg.neg :=
  (h.packets hi hj).ext (hi.add_measure (reflected_window hj))
    (hj.add_measure (reflected_window hi))

end Quench
end
