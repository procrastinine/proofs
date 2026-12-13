module

public import Quench.Response.WindowReading

/-!
# Removing the spatial window

For a smooth test supported where the window equals one, Fourier
inversion synthesizes its packet by superposing momentum readings.
Two additional derivatives make this superposition integrable against
the whole spectral measure.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped ContDiff FourierTransform

namespace Quench

def dualFrequency (θ : ℝ) := -(2 * Real.pi) * θ

def dualPacket (f : ℝ → ℝ) (θ : ℝ) := packet f (dualFrequency θ)

variable {f g χ : ℝ → ℝ} {μ σ : Measure Lab}

theorem dualFrequency_continuous : Continuous dualFrequency := by unfold dualFrequency;fun_prop

theorem dualPacket_continuous (hf : Continuous f) (hk : HasCompactSupport f) :
    Continuous (dualPacket f) := (packet_continuous hf hk).comp dualFrequency_continuous

theorem dualPacket_eq (f : ℝ → ℝ) : dualPacket f = 𝓕 (fun t => (f t : ℂ)) := by
  ext1 θ
  rw [dualPacket,packet_fourier,dualFrequency]
  have := Real.pi_pos
  field_simp

theorem dualPacket_integrable (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    Integrable (dualPacket f) volume := by
  obtain ⟨C,hC,hb⟩ := packet_bound hf hk
  refine (integrable_softWeight.const_mul C).mono'
    (dualPacket_continuous hf.continuous hk).aestronglyMeasurable (ae_of_all _ fun θ => ?_)
  refine (hb (dualFrequency θ)).trans (mul_le_mul_of_nonneg_left ?_ hC)
  refine pow_le_pow_left₀ (by positivity : 0 ≤ (1+|dualFrequency θ|)⁻¹)
    (inv_anti₀ (by positivity) (add_le_add le_rfl ?_)) _
  rw [dualFrequency,abs_mul,abs_neg]
  exact le_mul_of_one_le_left (abs_nonneg _) ((show 1 ≤ 2 * Real.pi by
    linarith [Real.two_le_pi]).trans (le_abs_self _))

theorem dualPacket_moment (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    Integrable (fun θ => ‖dualPacket f θ‖ * (1+|dualFrequency θ|)^2) volume := by
  have hs := (contDiff_infty_iff_deriv.mp hf).2
  have hs' := (contDiff_infty_iff_deriv.mp hs).2
  have hi := ((dualPacket_integrable hf hk).norm.add
    (dualPacket_integrable hs' hk.deriv.deriv).norm).const_mul 2
  have hc := dualPacket_continuous hf.continuous hk
  have hd := dualFrequency_continuous
  refine hi.mono' (by fun_prop) (ae_of_all _ fun θ => ?_)
  simp only [norm_mul, abs_norm,Real.norm_of_nonneg (sq_nonneg _),Pi.add_apply,
    dualPacket,packet_derivative hs hk.deriv,packet_derivative hf hk,norm_neg,norm_I,
    norm_real,Real.norm_eq_abs,mul_one]
  refine (mul_le_mul_of_nonneg_left (show (1+|dualFrequency θ|)^2 ≤
      2 * (1+|dualFrequency θ|^2) by nlinarith [sq_nonneg (1-|dualFrequency θ|)])
      (norm_nonneg (packet f (dualFrequency θ)))).trans_eq ?_
  ring

theorem dualPacket_inversion (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) (X : ℝ) :
    (∫ θ, dualPacket f θ * wave (-(dualFrequency θ)) X) = (f X:ℂ) := by
  have h := dualPacket_integrable hf hk
  rw [dualPacket_eq] at h
  have hi := congrFun ((continuous_ofReal.comp hf.continuous).fourierInv_fourier_eq
    (hf.continuous.integrable_of_hasCompactSupport hk).ofReal h) X
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul] at hi
  refine Eq.trans ?_ hi
  apply integral_congr_ae
  refine ae_of_all _ fun θ => ?_
  rw [dualPacket_eq]
  simp only [smul_eq_mul,wave,dualFrequency]
  rw [mul_comm]
  congr 4
  ring

theorem window_inversion (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hc : Continuous χ) (hl : HasCompactSupport χ) (hm : ∀ X ∈ tsupport f, χ X = 1) (p : ℝ) :
    (∫ θ, dualPacket f θ * packet χ (p-dualFrequency θ)) = packet f p := by
  let F (θ X : ℝ) := dualPacket f θ * (wave (p-dualFrequency θ) X * (χ X:ℂ))
  have h := dualPacket_continuous hf.continuous hk
  have hd := dualFrequency_continuous
  have hF : Continuous (Function.uncurry F) := by unfold F Function.uncurry wave;fun_prop
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine ((dualPacket_integrable hf hk).norm.mul_prod
      (hc.integrable_of_hasCompactSupport hl).norm).mono' hF.aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    simp [Function.uncurry,F,norm_wave]
  calc
    _ = ∫ θ, ∫ X, F θ X := by simp only [packet,F,integral_const_mul]
    _ = ∫ X, ∫ θ, F θ X := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      refine ae_of_all _ fun X => ?_
      simp only [F,wave_sub,← mul_assoc, integral_mul_const, dualPacket_inversion hf hk]
      by_cases hX : X ∈ tsupport f
      · rw [hm X hX,ofReal_one,mul_one,mul_comm]
      · simp [image_eq_zero_of_notMem_tsupport hX]

theorem window_product_bound {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hχ : ∀ p, ‖packet χ p‖ ≤ C * softWeight p)
    (hg : ∀ u, ‖packet g u‖ ≤ D * softWeight u) (κ : ℝ) (q : Lab) :
    ‖packet χ (q.1-κ) * packet g (-q.2)‖ ≤ C*D*(1+|κ|)^2 * windowWeight q := by
  rw [norm_mul]
  have hp := translated_packet hC hχ κ q.1
  refine (mul_le_mul hp (hg _) (norm_nonneg _) ((norm_nonneg _).trans hp)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (product_le_window q) (by positivity :
    0 ≤ C*D*(1+|κ|)^2))
  simp only [spaceWeight,timeWeight,softWeight,abs_neg]
  exact le_of_eq (by ring)

theorem window_product (hi : Integrable windowWeight μ)
    (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hl : HasCompactSupport g)
    (hs : ContDiff ℝ ∞ χ) (ht : HasCompactSupport χ) (hm : ∀ X ∈ tsupport f, χ X = 1) :
    (∫ θ, dualPacket f θ * ∫ q, packet χ (q.1-dualFrequency θ) * packet g (-q.2) ∂μ) =
      ∫ q, packet f q.1 * packet g (-q.2) ∂μ := by
  have := windowWeight_positive.finiteOnCompacts hi
  let F (θ : ℝ) (q : Lab) := dualPacket f θ * (packet χ (q.1-dualFrequency θ) * packet g (-q.2))
  have hc : Continuous (Function.uncurry F) := by
    have h := dualPacket_continuous hf.continuous hk
    have hd := dualFrequency_continuous
    have h' := packet_continuous hs.continuous ht
    have h'' := packet_continuous hg.continuous hl
    unfold F Function.uncurry
    fun_prop
  obtain ⟨C,hC,hχ⟩ := packet_bound hs ht
  obtain ⟨D,hD,hg'⟩ := packet_bound hg hl
  have hj : Integrable (Function.uncurry F) (volume.prod μ) := by
    refine (((dualPacket_moment hf hk).const_mul (C*D)).mul_prod hi).mono'
      hc.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    simp only [Function.uncurry,F]
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (window_product_bound hC hD hχ hg' _ _)
      (norm_nonneg _)).trans_eq (by ring)
  calc
    _ = ∫ θ, ∫ q, F θ q ∂μ := by simp only [F,integral_const_mul]
    _ = ∫ q, ∫ θ, F θ q ∂volume ∂μ := integral_integral_swap hj
    _ = _ := by simp only [F,← mul_assoc,integral_mul_const,window_inversion hf hk hs.continuous ht hm]

/-- The two measures have the same readings on all products of smooth compact tests. -/
def EqualPackets (μ σ : Measure Lab) : Prop :=
  ∀ f g : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ContDiff ℝ ∞ g → HasCompactSupport g →
    (∫ q, packet f q.1 * packet g (-q.2) ∂μ) = ∫ q, packet f q.1 * packet g (-q.2) ∂σ

theorem SameWindows.packets (h : SameWindows μ σ)
    (hi : Integrable windowWeight μ) (hj : Integrable windowWeight σ) :
    EqualPackets (μ+σ.map Neg.neg) (σ+μ.map Neg.neg) := by
  intro f g hf hk hg hl
  obtain ⟨M,hM⟩ := hk.isCompact.exists_bound_of_continuousOn
    (continuous_id.continuousOn (s := tsupport f))
  obtain ⟨χ,hs,ht,hm,he⟩ := h.time hi hj hg hl M
  have hu : ∀ X ∈ tsupport f, χ X = 1 := fun X hX => hm _ (hM X hX)
  rw [← window_product (hi.add_measure (reflected_window hj)) hf hk hg hl hs ht hu,
    ← window_product (hj.add_measure (reflected_window hi)) hf hk hg hl hs ht hu]
  simp only [he]

end Quench
end
