module

public import Quench.Response.UniversalCriterion

/-!
# Complex momentum shifts

A smooth window retains its quadratic momentum decay under complex
shifts in a compact set. Translating the window to the positive line
allows direct use of the Laplace packet identities.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Complex Metric
open scoped ContDiff

namespace Quench

variable {f : ℝ → ℝ} {K : Set ℂ}

theorem translate_to_positive (hs : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    ∃ r : ℝ, NullTest (fun X => f (X-r)) := by
  obtain ⟨M,hM⟩ := hk.isCompact.exists_bound_of_continuousOn
    (continuous_id.continuousOn (s := tsupport f))
  let r := M+1
  refine ⟨r,hs.comp (contDiff_id.sub contDiff_const),
    hk.comp_homeomorph (Homeomorph.subRight r),fun X hX => ?_⟩
  have hx : X-r ∈ tsupport f := tsupport_comp_subset_preimage f
    (show Continuous (fun X => X-r) by fun_prop) hX
  have hu : |X-r| ≤ M := hM _ hx
  exact (show 0 < X by unfold r at hu;linarith [(abs_le.mp hu).1])

theorem norm_shifted_wave (z : ℂ) (p r : ℝ) :
    ‖exp ((z-p)*I*r)‖ = ‖exp (z*I*r)‖ := by
  simp only [norm_exp,mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im,sub_re,sub_im,
    mul_zero,sub_zero,mul_one]

theorem NullTest.packet_strip (hf : NullTest f) (hK : IsCompact K) :
    ∃ C : ℝ, ∀ z ∈ K, ∀ p : ℝ, ‖packetLaplace f ((z-p)*I)‖ ≤ C := by
  obtain ⟨M,hM⟩ := (hK.prod hf.compact.isCompact).exists_bound_of_continuousOn
    (f := fun u : ℂ × ℝ => exp (u.1*I*(-u.2))) (by fun_prop)
  have hi := hf.smooth.continuous.integrable_of_hasCompactSupport (μ := volume) hf.compact
  refine ⟨∫ r, M * ‖f r‖,fun z hz p => ?_⟩
  refine norm_integral_le_of_norm_le (hi.norm.const_mul M) (ae_of_all _ fun r => ?_)
  by_cases hr : f r = 0
  · simp [hr]
  rw [norm_mul,norm_real]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [neg_mul,← mul_neg,← ofReal_neg,norm_shifted_wave]
  simpa only [ofReal_neg] using hM (z,r) ⟨hz,subset_closure hr⟩

theorem NullTest.packet_shift_bound (hf : NullTest f) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ p : ℝ,
      ‖packetLaplace f ((z-p)*I)‖ ≤ C * softWeight p := by
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨A,hA⟩ := hf.packet_strip hK
  obtain ⟨B,hB⟩ := hf.derivative.derivative.packet_strip hK
  refine ⟨2 * ((1+|R|)^2 * |A| + |B|),by positivity,fun z hz p => ?_⟩
  have h₁ := (hA z hz p).trans (le_abs_self _)
  have h₂ := (hB z hz p).trans (le_abs_self _)
  rw [hf.derivative.packet_by_parts,hf.packet_by_parts,norm_mul,norm_mul _ (packetLaplace f _),
    norm_mul,norm_I,mul_one,← mul_assoc,← sq] at h₂
  have hl : |p| ≤ |R| + ‖z-p‖ := by
    have hm : ‖z‖ ≤ |R| := (hR _ hz).trans (le_abs_self _)
    have ht := norm_sub_le z (z-(p:ℂ))
    rw [sub_sub_cancel,norm_real,Real.norm_eq_abs] at ht
    exact ht.trans (add_le_add hm le_rfl)
  have hu : (1+|p|)^2 ≤ 2 * ((1+|R|)^2+‖z-p‖^2) := by
    have ht : 1+|p| ≤ (1+|R|)+‖z-p‖ := by linarith
    exact (pow_le_pow_left₀ (by positivity) ht 2).trans (by
      nlinarith [sq_nonneg (1+|R|-‖z-p‖)])
  rw [softWeight,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  refine (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans ?_
  rw [mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)) h₂) (by norm_num)

def shiftedPacket (f : ℝ → ℝ) (r : ℝ) (z : ℂ) (p : ℝ) :=
  exp ((z-p)*I*r) * packetLaplace f ((z-p)*I)

theorem NullTest.shift_bound (hf : NullTest f) (hK : IsCompact K) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ p : ℝ, ‖shiftedPacket f r z p‖ ≤ C * softWeight p := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (f := fun z : ℂ => exp (z*I*r)) (by fun_prop)
  obtain ⟨C,hC,hb⟩ := hf.packet_shift_bound hK
  refine ⟨|M| * C,by positivity,fun z hz p => ?_⟩
  rw [shiftedPacket,norm_mul,norm_shifted_wave,mul_assoc |M|]
  exact mul_le_mul ((hM z hz).trans (le_abs_self _)) (hb z hz p) (norm_nonneg _) (abs_nonneg _)

theorem NullTest.shift_continuous (hf : NullTest f) (r : ℝ) (z : ℂ) :
    Continuous (shiftedPacket f r z) := by
  have hc : Continuous (packetLaplace f) := continuous_iff_continuousAt.mpr
    (fun z => (hf.packet_analytic z).continuousAt)
  unfold shiftedPacket
  fun_prop

theorem NullTest.shift_differentiable (hf : NullTest f) (r p : ℝ) (z : ℂ) :
    DifferentiableAt ℂ (fun w => shiftedPacket f r w p) z := by
  have hd : Differentiable ℂ (packetLaplace f) := fun z => (hf.packet_analytic z).differentiableAt
  unfold shiftedPacket
  fun_prop

theorem shiftedPacket_real (f : ℝ → ℝ) (κ p r : ℝ) :
    shiftedPacket (fun X => f (X-r)) r κ p = packet f (p-κ) := by
  have he : packetLaplace (fun X => f (X-r)) (((κ:ℂ)-p)*I) =
      packet (fun X => f (X-r)) (p-κ) := by
    apply integral_congr_ae
    refine ae_of_all _ fun X => ?_
    simp only [wave,ofReal_mul,ofReal_sub]
    rw [show -(((κ:ℂ)-p)*I) * X = (↑p-κ)*X*I by ring]
  rw [shiftedPacket,he,packet_translate,← mul_assoc,wave,← Complex.exp_add,ofReal_mul,
    ofReal_sub,show ((κ:ℂ)-p)*I*r+((p:ℂ)-κ)*r*I = 0 by ring,exp_zero,one_mul]

end Quench
end
