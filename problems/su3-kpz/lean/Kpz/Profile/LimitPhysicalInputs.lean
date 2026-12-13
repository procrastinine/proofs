import Kpz.Profile.LimitCoordinates
import Kpz.Profile.LimitSpectralProducts
import Kpz.Profile.ScatterQuantumLaw

/-!
# The physical phase comparison from the Green estimate

The continuum phase uses the explicit invariant distribution of
signed planes. A coupling on a common mark space gives the quantum
row next to each plane. Thus the only spectral input beyond the
one-row representation is the approximation in the charge state.
-/
noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}


open Scatter.Cell
open scoped NNReal

variable {C : Cutoff} {B M N U x t L k α ε H : ℝ}

namespace JointRows

variable {J : JointRows hS q Q κ}

variable [IsMarkovKernel κ]

lemma moments_ae (J : JointRows hS q Q κ) {X : Type*} [MeasurableSpace X]
    {r : ℝ≥0} {ν : Measure X} [IsProbabilityMeasure ν] {F : ℝ × Ω → X → ℂ}
    (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0)
    (hb : UniformBounds C d B) (hc : Constants d B L H)
    (hm : 4 ≤ ε*N) (hn : 1 ≤ N) (hl : 1 ≤ log (2*N))
    (he : 0 < ε) (hu : ε < 1/4)
    (hg : ∀ᵐ k ∂brillouin, |k| ≤ N^(-2+1/10:ℝ) → J.Derivative C L (ε*N) N k)
    (hf : Measurable (Function.uncurry F)) (hf₁ : ∀ p x, ‖F p x‖ = 1)
    (hr : ∀ p, poissonLoss r ν (F p) ≤
      |x| * N^2 * J.damping C 0 (ε*N) p + |t| * N^3 * J.damping C 1 (ε*N) p) :
    ∀ᵐ k ∂brillouin, |k| ≤ N^(-2+1/10:ℝ) →
      PhaseMoments q H N ε x t k (phaseLaw κ (J.coordinates C (ε*N) N r ν F) k) := by
  filter_upwards [J.regular_ae hh ht hq,hg] with k hk g hu'
  exact (g hu').moments hb hc hk hm hn hl he hu hf hf₁ hr

omit [IsMarkovKernel κ] in
lemma marked_action (J : JointRows hS q Q κ) {X : Type*} [MeasurableSpace X]
    {Ψ : ℝ → ℝ → ℝ → ℝ} {m : ℕ} {R : ℝ}
    (w : CoupledDistribution X Q Ψ m H N ε R x t) :
    Marks hS J.spectrum w.a w.l N w.A w.P (J.marked w) := J.field_marks w

theorem coupled_sample (J : JointRows hS q Q κ) {X : Type*} [MeasurableSpace X]
    {Ψ : ℝ → ℝ → ℝ → ℝ} {m : ℕ} {R : ℝ}
    (w : CoupledDistribution X Q Ψ m H N ε R x t) (hs : w.Samples C)
    (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0)
    (hb : UniformBounds C d B) (hc : Constants d B L H)
    (hm : 4 ≤ ε*N) (hn : 1 ≤ N) (hl : 1 ≤ log (2*N))
    (he : 0 < ε) (hu : ε < 1/4)
    (hg : ∀ᵐ k ∂brillouin, |k| ≤ N^(-2+1/10:ℝ) → J.Derivative C L (ε*N) N k) :
    Nonempty (SpectralSample X Ω hS q Q Ψ m H N ε R x t) := by
  have hf := J.marked_measurable w
  have hf₁ := J.marked_unit w
  have hp := J.sampled_coordinates w hb hm hs
  have hr := J.marked_loss w hb hm hn hs
  have hg' := J.moments_ae hh ht hq hb hc hm hn hl he hu hg hf hf₁ hr
  exact ⟨⟨w,κ,inferInstance,J.spectrum,J.marked w,hf,hf₁,_,hp,hg',J.marked_action w⟩⟩

theorem DerivativeEstimate.spectralProducts [NeZero (d-1)]
    (h : J.DerivativeEstimate C) (hb : UniformBounds C d B)
    (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0) :
    SpectralProducts (Cell.Mark d) Ω hS q (Cell.profile Q C hb.one) := by
  obtain ⟨L,hL,h⟩ := h
  obtain ⟨H,hH,hc⟩ := Constants.exists_ge d B hL
    (max (max (costConstant Q) ((d:ℝ)/4)) (max (probeWeight Q^2/2) (16*d*B)))
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hH
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₁
  obtain ⟨h₅,h₆⟩ := max_le_iff.mp h₂
  refine ⟨6,H,Q,hc.one,J.hermitian,J.traceless,h₃,h₄,h₅,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (exp 1)]
    with N hN hn hn' ε R he hu hr hr' x t
  have hl : 1 ≤ log (2*N) := (le_log_iff_exp_le (by positivity)).mpr (by linarith)
  have hm : 4 ≤ ε*N := by
    have hr₁ := (div_le_iff₀ he).mp hr
    have hr₂ : R ≤ N := by linarith
    exact hr₁.trans ((mul_le_mul_of_nonneg_right hr₂ he.le).trans_eq (mul_comm _ _))
  have hm' : ε*N ≤ N := mul_le_of_le_one_left (by positivity) (by linarith)
  have hw : Cell.Window C d B ε N := ⟨hb,NeZero.one_le,he,hu,by positivity,hm⟩
  have hR : 0 < R := lt_of_lt_of_le (by positivity) hr
  exact J.coupled_sample (hw.distribution Q hR h₆ x t) (hw.samples Q hR h₆ x t)
    hh ht hq hb hc hm hn hl he hu (hN _ hm hm')

end JointRows

end Kpz.Profile.Cut
