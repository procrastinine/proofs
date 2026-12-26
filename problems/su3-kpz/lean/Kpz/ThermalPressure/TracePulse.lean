import Kpz.ThermalPressure.PulseLimit
import Kpz.Profile.ScatterClassicalLimit
import Kpz.Profile.WaveProjection

/-!
# The pairing of the limiting phase with a test function

The phase of the exchange chain in the trace state is known on the scale of
the profile, and so is the limit of its two-point function against Schwartz
functions. The two-point function is the second difference of the phase, so
the pairing of the limiting phase with the second derivative of a test is
the pairing of the limiting profile with the test itself.
-/

noncomputable section

open Real Filter MeasureTheory SchwartzMap Matrix
open Kpz.Setting Kpz.Rows Kpz.Transport Kpz.Main Kpz.Profile
open scoped Topology

namespace Kpz.ThermalPressure.Pulse

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {G : ℝ → ℝ}

/-- The limiting phase of the exchange chain at time one. -/
def phaseShape (G : ℝ → ℝ) (x : ℝ) : ℝ := (|x| + gamma G x)/2

/-- The two-point function as a Fourier coefficient. -/
lemma ct_coefficient (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) (t : ℝ) (n : ℤ) :
    ∫ k, cos (n*k)*chargeCos q k t ∂brillouin = ct q t n := by
  have hs : Summable fun x : ℤ => |ct q t x| :=
    (Kpz.Profile.Nonlinear.summable_response hq h₀ ht t).abs
  obtain ⟨f,hf⟩ : ∃ f : ℤ → ℝ → ℝ, f = fun (x : ℤ) k => cos (n*k)*cos (x*k)*ct q t x := ⟨_,rfl⟩
  have hfi (x : ℤ) : Integrable (f x) brillouin := by
    rw [hf]; exact (integrable_cos_mul_cos n x).mul_const _
  have hfn (x : ℤ) : ∫ k, ‖f x k‖ ∂brillouin ≤ |ct q t x| := by
    calc _ ≤ ∫ _, |ct q t x| ∂brillouin := by
          refine integral_mono (hfi x).norm (integrable_const _) fun k => ?_
          rw [hf]
          simp only [Real.norm_eq_abs,abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _)
            (mul_le_one₀ (abs_cos_le_one _) (abs_nonneg _) (abs_cos_le_one _))
      _ = _ := by simp
  have h₁ := integral_tsum_of_summable_integral_norm hfi
    (Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hfn hs)
  have h₂ (k : ℝ) : ∑' x, f x k = cos (n*k)*chargeCos q k t := by
    unfold chargeCos
    rw [← tsum_mul_left]
    exact tsum_congr fun x => by rw [hf]; simp only; rw [mul_comm k]; ring
  simp only [h₂] at h₁
  rw [← h₁]
  have h₃ (x : ℤ) : ∫ k, f x k ∂brillouin =
      (if x = n then ct q t n/2 else 0) + (if x = -n then ct q t n/2 else 0) := by
    rw [hf]
    simp only
    rw [integral_mul_const,brillouin_cos_mul_cos,add_mul]
    congr 1
    · by_cases h : x = n
      · subst h; simp; ring
      · simp [h,Ne.symm h]
    · by_cases h : x = -n
      · subst h; rw [ct_even]; simp; ring
      · have : ¬ n = -x := fun h' => h (by omega)
        simp [h,this]
  rw [tsum_congr h₃,Summable.tsum_add (summable_of_ne_finset_zero (s := {n}) (by simp_all))
    (summable_of_ne_finset_zero (s := {-n}) (by simp_all)),tsum_ite_eq,tsum_ite_eq]
  ring

/-- The two-point function as the second difference of the phase. -/
lemma trace_difference (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) (t : ℝ) (n : ℤ) :
    (∫ k, (1 - cos (((n+1:ℤ):ℝ)*k)*chargeCos q k t)/Dk k^2 ∂brillouin) +
      (∫ k, (1 - cos (((n-1:ℤ):ℝ)*k)*chargeCos q k t)/Dk k^2 ∂brillouin) -
      2*(∫ k, (1 - cos ((n:ℝ)*k)*chargeCos q k t)/Dk k^2 ∂brillouin) = ct q t n := by
  have hi (a : ℝ) := phase_integrable hd hq h₀ ht a t
  rw [← ct_coefficient hq h₀ ht,← integral_const_mul,← integral_add' (hi _) (hi _),
    ← integral_sub' ((hi _).add (hi _)) ((hi _).const_mul 2)]
  refine integral_congr_ae ?_
  filter_upwards [ae_brillouin_Dk] with k hk
  have h₁ : Dk k^2 = 2*(1 - cos k) := by
    unfold Dk
    rw [mul_pow,sq_abs,Real.sin_sq_eq_half_sub,show 2*(k/2) = k by ring]
    ring
  have h₂ : 0 < 1 - cos k := by
    have := pow_pos hk 2
    rw [h₁] at this; linarith
  have h₃ : cos (((n+1:ℤ):ℝ)*k) + cos (((n-1:ℤ):ℝ)*k) = 2*cos (n*k)*cos k := by
    push_cast
    rw [show ((n:ℝ)+1)*k = n*k+k by ring,show ((n:ℝ)-1)*k = n*k-k by ring,cos_add,cos_sub]
    ring
  simp only [Pi.add_apply,Pi.sub_apply]
  rw [h₁]
  have h₄ : cos (((n+1:ℤ):ℝ)*k) = 2*cos (n*k)*cos k - cos (((n-1:ℤ):ℝ)*k) := by linarith
  rw [h₄]
  field_simp
  ring

/-- **The pairing of the limiting phase with a test.** -/
theorem phase_pairing [NeZero (d-1)] (hG : StrongLimit q G) (hd : 2 ≤ d) (hq : qᴴ = q)
    (h₀ : q ≠ 0) (ht : trace q = 0) (φ : 𝓢(ℝ,ℂ)) :
    ∫ x, first (first φ) x*(phaseShape G x:ℂ) = testLimit G φ := by
  obtain ⟨m,b,C,hb,hC,hP,_⟩ := hG.classical_phase hd hq h₀ ht Scatter.Cell.smoothCutoff
  have hGi := hG.integrable hd hq h₀ ht
  have hGe := hG.even hd hq h₀ ht
  obtain ⟨B,hB⟩ : ∃ B, B = (∫ p, |G p|)/π := ⟨_,rfl⟩
  have hBb (x) : |gamma G x| ≤ B := hB ▸ gamma_bound hGi x
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hBb 0)
  have hΦ : Continuous (phaseShape G) :=
    (continuous_abs.add (gamma_continuous hGi hGe)).div_const 2
  obtain ⟨W,hW⟩ : ∃ W : ℝ → ℤ → ℝ, W = fun N (n : ℤ) =>
      ∫ k, (1 - cos ((n:ℝ)*k)*chargeCos q k (N^3))/Dk k^2 ∂brillouin := ⟨_,rfl⟩
  have hlim := pulse_limit φ (W := W) hΦ (K := C*2^m+1+B) (a := m+1) hb (fun x => ?_) ?_
  · refine tendsto_nhds_unique (hlim.congr' ?_)
      ((hG.schwartz_tendsto hd hq h₀ ht φ).comp (tendsto_pow_atTop (α := ℝ) (three_ne_zero)))
    filter_upwards [eventually_gt_atTop (0:ℝ)] with N hN
    have h₁ : (N^3)^(2/3:ℝ) = N^2 := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hN.le,← Real.rpow_natCast]
      norm_num
    simp only [Function.comp,h₁]
    refine tsum_congr fun n => ?_
    rw [hW,← trace_difference hd hq h₀ ht (N^3) n]
  · have h₁ : 1 ≤ (1+|x|)^m := one_le_pow₀ (by linarith [abs_nonneg x])
    have h₂ : |phaseShape G x| ≤ (|x|+B)/2 := by
      unfold phaseShape
      rw [abs_div,abs_two]
      refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) zero_le_two
      rw [abs_abs]; linarith [hBb x]
    calc _ ≤ (1+B)*(1+|x|) := h₂.trans (by nlinarith [abs_nonneg x])
      _ ≤ (C*2^m+1+B)*((1+|x|)^m*(1+|x|)) := by
        refine mul_le_mul ?_ (le_mul_of_one_le_left (by positivity) h₁) (by positivity)
          (by positivity)
        linarith [show 0 ≤ C*2^m by positivity]
      _ = _ := by rw [pow_succ]
  · filter_upwards [hP,eventually_gt_atTop (0:ℝ)] with N hP hN n
    have h₁ := hP ((n:ℝ)/N^2) 1
    obtain ⟨x,hx⟩ : ∃ x, x = (n:ℝ)/N^2 := ⟨_,rfl⟩
    have h₂ : phaseMean q N x 1 = W N n/N^2 := by
      rw [hW]
      unfold phaseMean
      rw [hx,div_mul_cancel₀ _ (by positivity),one_mul]
    rw [← hx] at h₁ ⊢
    rw [h₂,scaledGamma_one,abs_one] at h₁
    refine h₁.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h₃ : (1+|x|+1)^m ≤ 2^m*(1+|x|)^m := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg x]) m
    have h₄ : (1+|x|)^m ≤ (1+|x|)^(m+1) :=
      pow_le_pow_right₀ (by linarith [abs_nonneg x]) (Nat.le_succ m)
    calc _ ≤ C*(2^m*(1+|x|)^m) := mul_le_mul_of_nonneg_left h₃ hC.le
      _ = (C*2^m)*(1+|x|)^m := by ring
      _ ≤ (C*2^m+1+B)*(1+|x|)^(m+1) := by
        refine mul_le_mul (by linarith) h₄ (by positivity) (by positivity)

end Kpz.ThermalPressure.Pulse
