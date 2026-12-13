module

public import Quench.Response.Contact

/-!
# From a spatial growth estimate to sublinear contact mass

A uniform bound C M^b on momentum intervals of radius M ≥ 1 gives
the same bound, up to a fixed factor, after smoothing. The estimate
passes to every positive part of a weighted limit. For b < 1 this
rules out any positive spectral contribution confined to the origin
of the spatial row.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Quench

variable {ν : ℕ → Measure Lab} {D b n C : ℝ} {μ ρ : Measure Lab} {l : Filter ℕ}

theorem MarginalGrowth.rescale (hg : MarginalGrowth ν Prod.fst D b) (hn : 1 ≤ n) :
    MarginalGrowth ν (fun q => q.1/n) (D*n^b) b := by
  have hp := zero_lt_one.trans_le hn
  intro i M hM
  have hu : 1 ≤ n*M := one_le_mul_of_one_le_of_one_le hn hM
  refine le_trans (measure_mono ?_) ((hg i (n*M) hu).trans_eq ?_)
  · intro q hq
    simpa [abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm] using hq
  · rw [Real.mul_rpow hp.le (zero_le_one.trans hM),mul_assoc]

theorem MarginalGrowth.smooth_mass (hg : MarginalGrowth ν Prod.fst D b)
    (hn : 1 ≤ n) (hD : 0 ≤ D) (hb : b < 2) (i : ℕ) :
    (∫ q, softWeight (q.1/n) ∂ν i) ≤ (D+D*2^b*(1-2^(b-2))⁻¹)*n^b := by
  have hm := (hg.rescale hn).mass (by fun_prop) (by positivity) hb i
  have hc : Continuous (fun q : Lab => softWeight (q.1/n)) :=
    softWeight_continuous.comp (by fun_prop : Continuous (fun q : Lab => q.1/n))
  rw [weighted,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hm
  have ht := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2)
    (sub_neg.mpr hb))
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (softWeight_pos _).le)
    hc.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq (by
    rw [ENNReal.toReal_ofReal (by positivity)]
    ring)

theorem MarginalGrowth.packet_mass [∀ i, IsFiniteMeasure (ν i)]
    (hg : MarginalGrowth ν Prod.fst D b) (hn : 1 ≤ n) (hD : 0 ≤ D) (hb : b < 2)
    (hC : 0 ≤ C) (hc : ∀ p, ‖packet unitProbe p‖ ≤ C * softWeight p) (i : ℕ) :
    (∫ q, ‖packet (narrow n) q.1‖ ∂ν i) ≤ C * ((D+D*2^b*(1-2^(b-2))⁻¹)*n^b) := by
  have hp := zero_lt_one.trans_le hn
  have ha : Continuous (fun q : Lab => softWeight (q.1/n)) :=
    softWeight_continuous.comp (by fun_prop : Continuous (fun q : Lab => q.1/n))
  have hi : Integrable (fun q : Lab => softWeight (q.1/n)) (ν i) :=
    (integrable_const (1:ℝ)).mono' ha.aestronglyMeasurable (ae_of_all _ fun q => by
      rw [Real.norm_of_nonneg (softWeight_pos _).le];exact softWeight_le_one _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hg.smooth_mass hn hD hb i) hC)
  rw [← integral_const_mul]
  refine integral_mono (spatial_packet_integrable (spaceWeight_labWeight.integrable_finite _)
    (narrow_smooth n) (narrow_compact hp)).norm (hi.const_mul C) ?_
  intro q
  simp only [packet_narrow hp]
  exact hc _

theorem MarginalGrowth.sublinear [∀ i, IsFiniteMeasure (ν i)] [l.NeBot]
    (hg : MarginalGrowth ν Prod.fst D b) (hD : 0 ≤ D) (hb : b < 1)
    (hw : WeightedLimit ν l spaceWeight μ) (hr : ρ ≤ μ) : SublinearRow ρ := by
  obtain ⟨C,hC,hc⟩ := packet_bound unitProbe_smooth unitProbe_compact
  have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr hb)).const_mul
    (C * (D+D*2^b*(1-2^(b-2))⁻¹))
  rw [mul_zero] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_nonneg (inv_pos.mpr hn).le (integral_nonneg fun _ => norm_nonneg _)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp := zero_lt_one.trans_le hn
  have hi := spatial_packet_integrable hw.limiting (narrow_smooth n) (narrow_compact hp)
  obtain ⟨B,hB⟩ := packet_decay (narrow_smooth n) (narrow_compact hp)
  have hc' : Controlled spaceWeight (fun q => ‖packet (narrow n) q.1‖) :=
    ⟨((packet_continuous (narrow_smooth n).continuous (narrow_compact hp)).comp continuous_fst).norm,
      B, fun q => by rw [norm_norm];exact hB _⟩
  have hm := le_of_tendsto (hw.integrals spaceWeight_labWeight.toPositiveWeight hc')
    (.of_forall (hg.packet_mass hn hD (by linarith) hC hc))
  have hρ := integral_mono_measure hr (ae_of_all _ fun _ => norm_nonneg _) hi.norm
  refine (mul_le_mul_of_nonneg_left (hρ.trans hm) (inv_pos.mpr hp).le).trans_eq ?_
  rw [neg_sub,Real.rpow_sub_one hp.ne']
  ring

end Quench
end
