module

public import Quench.Response.HeatConverse

/-!
# Excluding a contact term in the spatial row

Measurements at positive separation cannot see a term concentrated
at the origin. We prove that a positive residual spectrum cannot
produce such a term if its smoothed momentum mass grows sublinearly.
The argument uses two successive compact smooth averages of the row.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped ContDiff ComplexConjugate

namespace Quench

def SpatialContact (μ : Measure Lab) : Prop :=
  ∀ f, NullTest f → (∫ q, packet f q.1 ∂μ) = 0

def rowAverage (μ : Measure Lab) (n X : ℝ) := ∫ q, wave q.1 X * packet (narrow n) q.1 ∂μ

def SublinearRow (μ : Measure Lab) : Prop :=
  Tendsto (fun n : ℝ => n⁻¹ * ∫ q, ‖packet (narrow n) q.1‖ ∂μ) atTop (𝓝 0)

variable {n X : ℝ} {μ : Measure Lab} {f : ℝ → ℝ}

theorem packet_narrow_real (n p : ℝ) : conj (packet (narrow n) p) = packet (narrow n) p := by
  rw [packet,← integral_conj,← integral_neg_eq_self
    (fun X => wave p X * (narrow n X : ℂ)) volume]
  apply integral_congr_ae
  refine ae_of_all _ fun X => ?_
  simp only [map_mul,conj_wave,conj_ofReal]
  simp only [narrow,mul_neg,unitProbe,
    ContDiffBump.normed_neg,wave,neg_mul]

theorem narrow_translate (hn : 0 < n) (hX : n⁻¹ < X) :
    NullTest (fun Y => narrow n (Y-X)) := by
  refine ⟨(narrow_smooth n).comp (contDiff_id.sub contDiff_const),
    (narrow_compact hn).comp_homeomorph (Homeomorph.subRight X),fun Y hY => ?_⟩
  have h : Y ∈ tsupport (unitProbe ∘ (fun Y => n*(Y-X))) :=
    tsupport_comp_subset (g := fun a => n*a) (mul_zero _) _ hY
  have h' := unitProbe_support (tsupport_comp_subset_preimage unitProbe
    (show Continuous (fun Y => n*(Y-X)) by fun_prop) h)
  rw [abs_mul, abs_of_pos hn,← le_div_iff₀' hn, one_div] at h'
  exact (show 0 < Y by linarith [(abs_le.mp h').1])

theorem rowAverage_translate (μ : Measure Lab) (n X : ℝ) :
    rowAverage μ n X = ∫ q, packet (fun Y => narrow n (Y-X)) q.1 ∂μ := by
  simp only [rowAverage,packet_translate]

theorem rowAverage_neg (μ : Measure Lab) (n X : ℝ) :
    rowAverage μ n (-X) = conj (rowAverage μ n X) := by
  rw [rowAverage,rowAverage,← integral_conj]
  simp only [map_mul,packet_narrow_real,conj_wave]
  simp only [wave,neg_mul,mul_neg]

theorem SpatialContact.off (h : SpatialContact μ) (hn : 0 < n) (hX : n⁻¹ < |X|) :
    rowAverage μ n X = 0 := by
  have he : rowAverage μ n |X| = 0 := by rw [rowAverage_translate,h _ (narrow_translate hn hX)]
  rcases le_total 0 X with hx|hx
  · rwa [abs_of_nonneg hx] at he
  · rw [abs_of_nonpos hx,rowAverage_neg] at he
    simpa using congrArg conj he

theorem spatial_packet_integrable (hi : Integrable spaceWeight μ)
    (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    Integrable (fun q => packet f q.1) μ := by
  obtain ⟨C,hC⟩ := packet_decay hf hk
  exact (hi.const_mul C).mono' ((packet_continuous hf.continuous hk).comp
    continuous_fst).aestronglyMeasurable (ae_of_all _ fun q => hC _)

theorem rowAverage_bound (hi : Integrable spaceWeight μ) (hn : 0 < n) (X : ℝ) :
    ‖rowAverage μ n X‖ ≤ ∫ q, ‖packet (narrow n) q.1‖ ∂μ :=
  norm_integral_le_of_norm_le (spatial_packet_integrable hi (narrow_smooth n) (narrow_compact hn)).norm
    (ae_of_all _ fun _ => by rw [norm_mul,norm_wave,one_mul])

theorem rowAverage_pair (hi : Integrable spaceWeight μ) (hn : 0 < n)
    (hf : Continuous f) (hk : HasCompactSupport f) :
    (∫ X, (f X:ℂ) * rowAverage μ n X) =
      ∫ q, packet f q.1 * packet (narrow n) q.1 ∂μ := by
  have := spaceWeight_labWeight.toPositiveWeight.finiteOnCompacts hi
  let F (X : ℝ) (q : Lab) := (f X:ℂ) * (wave q.1 X * packet (narrow n) q.1)
  have hr := (narrow_smooth n).continuous
  have hc := packet_continuous hr (narrow_compact hn)
  have hh : Continuous (Function.uncurry F) := by unfold F Function.uncurry wave;fun_prop
  have hj := spatial_packet_integrable hi (narrow_smooth n) (narrow_compact hn)
  have hm : Integrable (Function.uncurry F) (volume.prod μ) := by
    refine ((hf.integrable_of_hasCompactSupport hk).norm.mul_prod hj.norm).mono'
      hh.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    simp [Function.uncurry,F,norm_wave]
  calc
    _ = ∫ X, ∫ q, F X q ∂μ := by simp only [F,rowAverage,integral_const_mul]
    _ = ∫ q, ∫ X, F X q ∂volume ∂μ := integral_integral_swap hm
    _ = _ := by simp only [F,← mul_assoc,mul_comm (↑(f _):ℂ) (wave _ _),integral_mul_const,packet]

theorem SpatialContact.pair_bound (h : SpatialContact μ) (hi : Integrable spaceWeight μ)
    (hn : 0 < n) {C : ℝ} (hC : ∀ X, ‖f X‖ ≤ C) :
    ‖∫ X, (f X:ℂ) * rowAverage μ n X‖ ≤
      2*C*(n⁻¹ * ∫ q, ‖packet (narrow n) q.1‖ ∂μ) := by
  let D := C * ∫ q, ‖packet (narrow n) q.1‖ ∂μ
  let K := Icc (-n⁻¹) n⁻¹
  have hk : MeasurableSet K := measurableSet_Icc
  have hj : Integrable (K.indicator (fun _ => D)) volume :=
    (integrable_indicator_iff hk).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  refine (norm_integral_le_of_norm_le hj (ae_of_all _ fun X => ?_)).trans_eq ?_
  · by_cases hX : X ∈ K
    · rw [indicator_of_mem hX,norm_mul,norm_real]
      exact mul_le_mul (hC X) (rowAverage_bound hi hn X) (norm_nonneg _)
        ((norm_nonneg _).trans (hC X))
    · rw [indicator_of_notMem hX, h.off hn (lt_of_not_ge (fun hx => hX (abs_le.mp hx))),
        mul_zero,norm_zero]
  · rw [integral_indicator_const _ hk,Measure.real]
    unfold K
    rw [Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith [inv_pos.mpr hn] : 0 ≤ n⁻¹ - -n⁻¹),smul_eq_mul]
    unfold D
    ring

theorem SpatialContact.all (h : SpatialContact μ) (hi : Integrable spaceWeight μ)
    (hu : SublinearRow μ) (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    (∫ q, packet f q.1 ∂μ) = 0 := by
  have hj := spatial_packet_integrable hi hf hk
  have ht : Tendsto (fun n => ∫ q, packet f q.1 * packet (narrow n) q.1 ∂μ)
      atTop (𝓝 (∫ q, packet f q.1 ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hj.norm
      (ae_of_all _ fun q => ?_)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact hj.aestronglyMeasurable.mul
        (spatial_packet_integrable hi (narrow_smooth n) (narrow_compact hn)).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with n hn
      refine ae_of_all _ fun q => ?_
      rw [norm_mul,packet_narrow hn]
      exact mul_le_of_le_one_right (norm_nonneg _) (packet_unitProbe_norm _)
    · simpa only [mul_one] using (packet_narrow_limit q.1).const_mul (packet f q.1)
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hf.continuous
  have ht' := Tendsto.const_mul (2*C) hu
  rw [mul_zero] at ht'
  refine tendsto_nhds_unique ht (squeeze_zero_norm' ?_ ht')
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← rowAverage_pair hi hn hf.continuous hk]
  exact h.pair_bound hi hn hC

theorem SpatialContact.zero (h : SpatialContact μ) (hi : Integrable spaceWeight μ)
    (hu : SublinearRow μ) : μ = 0 := by
  have he (n X : ℝ) (hn : 0 < n) : rowAverage μ n X = 0 := by
    rw [rowAverage_translate]
    exact h.all hi hu ((narrow_smooth n).comp (contDiff_id.sub contDiff_const))
      ((narrow_compact hn).comp_homeomorph (Homeomorph.subRight X))
  have hz (n : ℝ) (hn : 0 < n) : ∀ᵐ q ∂μ, packet (narrow n) q.1 = 0 := by
    have h₁ := rowAverage_pair hi hn (narrow_smooth n).continuous (narrow_compact hn)
    have h₂ (p : ℝ) : packet (narrow n) p * packet (narrow n) p =
        (↑(‖packet (narrow n) p‖^2) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,packet_narrow_real]
    simp only [fun X => he n X hn,mul_zero,integral_zero,h₂,integral_complex_ofReal] at h₁
    have ht := spatial_packet_integrable hi (narrow_smooth n) (narrow_compact hn)
    have hj : Integrable (fun q => ‖packet (narrow n) q.1‖^2) μ := by
      refine ht.norm.mono' (by have := packet_continuous (narrow_smooth n).continuous (narrow_compact hn);fun_prop) (ae_of_all _ fun q => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _),sq,packet_narrow hn]
      exact mul_le_of_le_one_right (norm_nonneg _) (packet_unitProbe_norm _)
    have h₃ := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hj).mp
      (Complex.ofReal_eq_zero.mp h₁.symm)
    filter_upwards [h₃] with q hq
    simpa using hq
  apply ae_eq_bot.mp
  apply eventually_false_iff_eq_bot.mp
  have ha : ∀ᵐ q ∂μ, ∀ m : ℕ, packet (narrow (m+1)) q.1 = 0 :=
    ae_all_iff.mpr fun _ => hz _ (by positivity)
  filter_upwards [ha] with q hq
  have ht : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hc := (packet_narrow_limit q.1).comp ht
  simp only [Function.comp_def,hq] at hc
  exact one_ne_zero (tendsto_nhds_unique hc tendsto_const_nhds)

end Quench
end
