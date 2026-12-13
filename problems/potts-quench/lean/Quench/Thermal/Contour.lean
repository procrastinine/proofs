module

public import Quench.Thermal.Boundary

/-!
# Fourier coefficients of the cylinder kernel

Deform the interval from a positive angle to π into two vertical
half-lines. The right side has real values. As the left side approaches
the slit, its imaginary part is the integrable jump above height r.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped Real Interval

namespace Quench.Thermal

variable {x r δ : ℝ}

theorem cylinder_continuous (x : ℝ) (hr : 0 < r) : Continuous (cylinder x r) := by
  unfold cylinder
  exact (show Continuous (fun θ => 2 * (Real.cosh r - Real.cos θ)) by fun_prop).rpow_const
    (fun θ => Or.inl (cylinder_gap hr θ).ne')

theorem horizontal_continuous (x : ℝ) (hr : 0 < r) (m : ℕ) :
    Continuous (fun θ : ℝ => cylinderMode x r m θ) := by
  simp only [cylinderMode_real x m hr]
  exact (show Continuous (fun θ : ℝ => exp (m * ((θ:ℂ)*I))) by fun_prop).mul
    (continuous_ofReal.comp (cylinder_continuous x hr))

def bottom (x r : ℝ) (m : ℕ) (δ : ℝ) := ∫ θ : ℝ in δ..π, cylinderMode x r m θ

def vertical (x r : ℝ) (m : ℕ) (θ : ℝ) :=
  ∫ u : ℝ in Ioi 0, cylinderMode x r m (θ + u*I)

theorem contour_eq (hx : 0 < x) (hx' : x < 1) (hr : 0 < r) (m : ℕ) (hd : δ ∈ Ioo 0 π) :
    bottom x r m δ + I * vertical x r m π - I * vertical x r m δ = 0 := by
  have hd' (z : ℂ) (hz : z.re ∈ [[δ,π]]) : DifferentiableAt ℂ (cylinderMode x r m) z := by
    rw [uIcc_of_le hd.2.le] at hz
    exact cylinderMode_diff x m hr ⟨hd.1.trans_le hz.1,hz.2.trans_lt (by linarith [Real.pi_pos])⟩
  have hc : ContinuousOn (cylinderMode x r m) ([[δ,π]] ×ℂ Ici 0) :=
    fun z hz => (hd' z hz.1).continuousAt.continuousWithinAt
  have he := integral_boundary_unbounded_rect_eq_zero_of_differentiable_on_off_countable_of_integrable_on
    0 hc ∅ countable_empty (fun z hz => hd' z ⟨hz.1.1.1.le,hz.1.1.2.le⟩)
    (vertical_integrable hx hx' hr m δ) (vertical_integrable hx hx' hr m π)
    ((cylinderMode_decay hx r m).mono_left inf_le_left)
  simpa only [ofReal_zero,zero_mul,add_zero,smul_eq_mul,bottom,vertical] using he

theorem vertical_limit (hx : 0 < x) (hx' : x < 1) (hr : 0 < r) (m : ℕ) :
    Tendsto (vertical x r m) (𝓝[>] 0) (𝓝 (vertical x r m 0)) := by
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun θ => (vertical_integrable hx hx' hr m θ).aestronglyMeasurable)
    (.of_forall (vertical_bound_ae hx hr m)) (edgeBound_integrable hx hx' r).integrableOn ?_
  have hn : ∀ᵐ u : ℝ ∂volume.restrict (Ioi (0:ℝ)), u ≠ r := by rw [ae_iff];simp
  filter_upwards [ae_restrict_mem measurableSet_Ioi,hn] with u hu hne
  exact left_limit x m hr hu hne

theorem contour_endpoint (hx : 0 < x) (hx' : x < 1) (hr : 0 < r) (m : ℕ) :
    bottom x r m 0 + I * vertical x r m π - I * vertical x r m 0 = 0 := by
  have hc : Continuous (bottom x r m) := by
    unfold bottom
    simp_rw [intervalIntegral.integral_symm π _]
    exact (intervalIntegral.continuous_primitive
      (horizontal_continuous x hr m).intervalIntegrable π).neg
  have ht := (((hc.tendsto 0).mono_left nhdsWithin_le_nhds).add_const
    (I * vertical x r m π)).sub ((vertical_limit hx hx' hr m).const_mul I)
  have he : Tendsto (fun δ => bottom x r m δ + I * vertical x r m π - I * vertical x r m δ)
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with δ hd
    exact (contour_eq hx hx' hr m hd).symm
  exact tendsto_nhds_unique ht he

theorem vertical_pi_im (hx : 0 < x) (hx' : x < 1) (hr : 0 < r) (m : ℕ) :
    (vertical x r m π).im = 0 := by
  have he := integral_im (vertical_integrable hx hx' hr m π)
  simp only [RCLike.im_to_complex,vertical_pi,integral_zero] at he
  exact he.symm

theorem vertical_zero_im (hx : 0 < x) (hx' : x < 1) (hr : 0 < r) (m : ℕ) :
    (vertical x r m 0).im =
      -Real.sin (π*x) * ∫ u in Ioi r, decay m u * (2*(Real.cosh u - Real.cosh r)) ^ (-x) := by
  have he := integral_im (vertical_integrable hx hx' hr m 0)
  simp only [RCLike.im_to_complex] at he
  refine he.symm.trans ?_
  rw [← integral_const_mul, ← inter_eq_self_of_subset_right (show Ioi r ⊆ Ioi (0:ℝ) from
    Ioi_subset_Ioi hr.le), ← setIntegral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  have hn : ∀ᵐ u : ℝ ∂volume.restrict (Ioi (0:ℝ)), u ≠ r := by rw [ae_iff];simp
  filter_upwards [ae_restrict_mem measurableSet_Ioi,hn] with u hu hne
  rw [vertical_jump x m hr hu hne]
  rfl

theorem bottom_re (x : ℝ) (hr : 0 < r) (m : ℕ) :
    (bottom x r m 0).re = ∫ θ in Ioc (0:ℝ) π, cylinder x r θ * Real.cos (m*θ) := by
  rw [bottom,intervalIntegral.integral_of_le Real.pi_pos.le]
  have he := integral_re ((horizontal_continuous x hr m).intervalIntegrable
    (μ := volume) 0 π).1
  simp only [RCLike.re_to_complex] at he
  refine he.symm.trans ?_
  apply integral_congr_ae
  refine ae_of_all _ fun θ => ?_
  dsimp only
  rw [cylinderMode_real x m hr]
  simp [exp_re,mul_re,mul_im,mul_comm]

theorem coefficient_reflection (x : ℝ) (hr : 0 < r) (m : ℕ) :
    coefficient (cylinder x r) m = 2 * (bottom x r m 0).re := by
  let F (θ : ℝ) := cylinder x r θ * Real.cos (m*θ)
  have hc : Continuous F := (cylinder_continuous x hr).mul (by fun_prop)
  have hs (θ : ℝ) : F (2*π-θ) = F θ := by
    unfold F cylinder
    rw [Real.cos_two_pi_sub,mul_sub (m:ℝ),Real.cos_nat_mul_two_pi_sub]
  have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := π) F (2*π)
  simp only [hs,sub_zero,show 2*π - π = π by ring] at he
  rw [coefficient,circle,bottom_re x hr,← intervalIntegral.integral_of_le (by positivity),
    ← intervalIntegral.integral_of_le Real.pi_pos.le]
  change (∫ θ in (0:ℝ)..2*π, F θ) = 2 * ∫ θ in (0:ℝ)..π, F θ
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 π)
    (hc.intervalIntegrable π (2*π)),← he,two_mul]

theorem cylinder_coefficient (hx : 0 < x) (hx' : x < 1) (hr : 0 < r) (m : ℕ) :
    coefficient (cylinder x r) m =
      2 * Real.sin (π*x) * ∫ u in Ioi r, decay m u * (2*(Real.cosh u - Real.cosh r)) ^ (-x) := by
  have he := congrArg re (contour_endpoint hx hx' hr m)
  simp only [sub_re,add_re,mul_re,I_re,I_im,zero_mul,one_mul,zero_sub,zero_re,
    vertical_pi_im hx hx' hr,vertical_zero_im hx hx' hr] at he
  rw [coefficient_reflection x hr]
  linarith

end Quench.Thermal
end
