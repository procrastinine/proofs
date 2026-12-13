module

public import Quench.Response.EntirePacket

/-!
# Entire dependence on scaled momentum

Propagation allows a fixed compact window at a fixed time. The weighted
spectral bound then gives an entire extension in momentum. A set with
one finite accumulation point suffices for uniqueness on that time slice.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Complex Metric
open scoped ContDiff

namespace Quench

def complexProbe (f : ℝ → ℝ) (r s : ℝ) (z : ℂ) (q : Lab) :=
  I * (shiftedPacket f r z q.1 * sharp (-q.2) s -
    shiftedPacket f r z (-q.1) * sharp q.2 s)

def EntireMomentum (L : ℝ × ℝ → ℂ) : Prop :=
  ∀ s : ℝ, ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F univ ∧ ∀ κ : ℝ, F κ = L (κ,s)

variable {f : ℝ → ℝ} {μ : Measure Lab} {V x A γ : ℝ} {L G : ℝ × ℝ → ℂ}

theorem NullTest.complexProbe_continuous (hf : NullTest f) (r s : ℝ) (z : ℂ) :
    Continuous (complexProbe f r s z) := by
  have h₁ : Continuous (fun q : Lab => sharp (-q.2) s) :=
    sharp_continuous.comp (continuous_snd.neg.prodMk continuous_const)
  have h₂ : Continuous (fun q : Lab => sharp q.2 s) :=
    sharp_continuous.comp (continuous_snd.prodMk continuous_const)
  have hh := hf.shift_continuous r z
  exact continuous_const.mul (((hh.comp continuous_fst).mul h₁).sub
    ((hh.comp continuous_fst.neg).mul h₂))

theorem NullTest.complexProbe_analytic (hf : NullTest f) (hi : Integrable windowWeight μ)
    (r s : ℝ) : AnalyticOnNhd ℂ (fun z => ∫ q, complexProbe f r s z q ∂μ) univ := by
  intro z _
  obtain ⟨C,hC,hb⟩ := hf.shift_bound (isCompact_closedBall z 1) r
  refine analytic_integral (F := complexProbe f r s)
    (fun w => (hf.complexProbe_continuous r s w).aestronglyMeasurable)
    (hi.const_mul (2*C*(2+|s|))) ?_
  filter_upwards [closedBall_mem_nhds z one_pos] with w hw
  intro q
  refine ⟨(((hf.shift_differentiable r q.1 w).mul_const (sharp (-q.2) s)).sub
      ((hf.shift_differentiable r (-q.1) w).mul_const (sharp q.2 s))).const_mul I,?_⟩
  have hh (p E : ℝ) : ‖shiftedPacket f r w p * sharp E s‖ ≤
      C * softWeight p * ((2+|s|)*(1+|E|)⁻¹) := by
    rw [norm_mul]
    exact mul_le_mul (hb _ hw p) (sharp_decay E s) (norm_nonneg _)
      (mul_nonneg hC (softWeight_pos _).le)
  rw [complexProbe,norm_mul,norm_I,one_mul]
  refine (norm_sub_le _ _).trans ((add_le_add (hh q.1 (-q.2)) (hh (-q.1) q.2)).trans_eq ?_)
  simp only [windowWeight,spaceWeight,softWeight,abs_neg]
  ring

theorem endpoint_entire (hi : Integrable windowWeight μ)
    (hs : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) : EntireMomentum (endpoint μ f) := by
  intro s
  obtain ⟨r,hf⟩ := translate_to_positive hs hk
  refine ⟨_,hf.complexProbe_analytic hi r s,fun κ => ?_⟩
  simp only [complexProbe,shiftedPacket_real,endpoint,endpointProbe]

theorem WindowFormula.entire (h : WindowFormula μ V L) (hi : Integrable windowWeight μ) :
    EntireMomentum L := by
  intro s
  obtain ⟨χ,hs,hk,hb,hχ⟩ := wide_window (2*V*|s| + 2)
  obtain ⟨F,ha,hF⟩ := endpoint_entire hi hs hk s
  exact ⟨F,ha,fun κ => (hF _).trans (h _ hs hk hb (κ,s) hχ).symm⟩

theorem EntireMomentum.unique (hL : EntireMomentum L) (hG : EntireMomentum G) {s κ₀ : ℝ}
    (he : ∃ᶠ κ in 𝓝[≠] κ₀, L (κ,s) = G (κ,s)) (κ : ℝ) : L (κ,s) = G (κ,s) := by
  obtain ⟨F,hF,hf⟩ := hL s
  obtain ⟨H,hH,hh⟩ := hG s
  have ht : Tendsto Complex.ofReal (𝓝[≠] κ₀) (𝓝[≠] (κ₀ : ℂ)) :=
    continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (fun _ hp => ofReal_injective.ne hp)
  have hu : F = H := hF.eq_of_frequently_eq hH (ht.frequently
    (he.mono fun p hp => by rw [hf,hh,hp]))
  rw [← hf,← hh,hu]

theorem continuum_formula (hγ : |γ| ≤ 1) (hx : 0 < x) (hx' : x < 1) (hA : 0 ≤ A) :
    WindowFormula (continuum γ x A) (1+|γ|) (fun y => A * energyCurve x γ y.1 y.2) := by
  intro χ hs hk _ y hχ
  have ht : CoversCone χ γ y.2 := by
    intro X hX
    exact hχ X (by linarith [mul_nonneg (show 0 ≤ 1+|γ| by positivity) (abs_nonneg y.2)])
  dsimp only
  rw [← curve_eq_energy hx hx']
  exact (endpoint_continuum hx hx' hA hs.continuous hk ht
    ((endpointProbe_controlled hs hk (le_refl windowWeight) y).integrable
      (continuum_window hγ hx hx' A))).symm

end Quench
end
