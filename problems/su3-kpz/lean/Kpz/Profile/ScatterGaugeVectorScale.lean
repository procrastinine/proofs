import Kpz.Profile.ScatterGaugeWindowLaw

/-!
# Spectral inputs uniform over all Green windows

A derivative estimate selects one threshold in the lattice scale.
Above that threshold both the direct vector estimate and the comparison
of finite lists are available, without a common choice of exceptional
momenta for all cutoffs.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Cut.JointRows
open Scatter Scatter.Cell Gauge

variable {d n : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η N x t k K B R H L δ u : ℝ}
  {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {ν : Measure X} [IsProbabilityMeasure ν] {r : ℝ≥0}
  {κ : Kernel ℝ Ω} [IsMarkovKernel κ] {F : ℝ × Ω → X → ℂ}
  {Z : ℝ × Ω → PhaseState} {μ : Measure PhaseState} [IsProbabilityMeasure μ]
variable {C : Cutoff} [NeZero (d-1)] (J : JointRows hS q Q κ)

structure VectorScale (hb : UniformBounds C d B) (H δ N : ℝ) : Prop where
  test : TestScale N δ
  budget : LawBudget Q H
  large : 16*d*B ≤ H
  spectral : ∀ ε : ℝ, ∀ he : 0 < ε, ε < 1/4 → 4 ≤ ε*N →
    ∀ K : ℝ, 1 ≤ K → K ≤ N^(1/10:ℝ) → ∀ x t : ℝ,
      Gauge.Approximation κ (J.listCoordinates hb he N x t) N x t (vectorBudget H N ε x t K)

variable {J} {hb : UniformBounds C d B}

theorem DerivativeEstimate.vector_scales (h : J.DerivativeEstimate C)
    (hb : UniformBounds C d B) (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0) :
    ∃ H δ : ℝ, 1 ≤ H ∧ 0 < δ ∧ ∀ᶠ N : ℝ in atTop, J.VectorScale hb H δ N := by
  obtain ⟨L,hL,h⟩ := h
  obtain ⟨H,hH,hc⟩ := Constants.exists_ge d B hL
    (max (max (costConstant Q) ((d:ℝ)/4)) (max (probeWeight Q^2/2) (16*d*B)))
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hH
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₁
  obtain ⟨h₅,h₆⟩ := max_le_iff.mp h₂
  obtain ⟨δ,hδ,hδ'⟩ := test_scale
  refine ⟨H,δ,hc.one,hδ,?_⟩
  filter_upwards [h,hδ',eventually_ge_atTop (exp 1)] with N hN hd hn
  have hn' := hd.scale
  have h₀ := zero_lt_one.trans_le hn'
  have hl : 1 ≤ log (2*N) := (le_log_iff_exp_le (by positivity)).mpr (by linarith)
  refine ⟨hd,⟨hc.one,h₄,h₅,h₃⟩,h₆,?_⟩
  intro ε he hu hm K hK hK' x t
  have hw : Cell.Window C d B ε N := ⟨hb,NeZero.one_le,he,hu,h₀,hm⟩
  exact J.window_approximation hw hh ht hq hc h₆ hn' hl hK hK'
    (hN _ hm (mul_le_of_le_one_left h₀.le (by linarith))) x t

namespace VectorScale

variable (h : J.VectorScale hb H δ N)
include h

lemma window (he : 0 < ε) (hu : ε < 1/4) (hm : 4 ≤ ε*N) : Cell.Window C d B ε N :=
  ⟨hb,NeZero.one_le,he,hu,zero_lt_one.trans_le h.test.scale,hm⟩

theorem raw (he : 0 < ε) (hu : ε < 1/4) (hm : 4 ≤ ε*N)
    (hK : 1 ≤ K) (hK' : K ≤ N^(1/10:ℝ)) (x t : ℝ) :
    Integrable (deviation (J.relativeMean hb he N x t)) (brillouin ⊗ₘ κ) ∧
      J.windowCost hb he N x t ≤ vectorBudget H N ε x t K := by
  have ha := h.spectral ε he hu hm K hK hK' x t
  have he' := J.window_deviation (h.window he hu hm) x t
  refine ⟨ha.integrable.congr he',?_⟩
  unfold windowCost expense
  rw [←integral_congr_ae he']
  exact ha.small

theorem conclusion (he : 0 < ε) (hu : ε < 1/4) (hm : 4 ≤ ε*N)
    {D : ℝ} (hd : J.windowCost hb he N x t ≤ D)
    (hH : 16*d*B ≤ R) (hK : 0 < K) :
    J.VectorBound C ((h.window he hu hm).distribution Q hK hH x t) D := by
  let w := h.window he hu hm
  have ha := h.spectral ε he hu hm 1 le_rfl (one_le_rpow h.test.scale (by norm_num)) x t
  have he' := J.window_deviation w x t
  unfold windowCost expense at hd
  rw [←integral_congr_ae he'] at hd
  exact J.to_vector_bound _ (w.samples Q hK hH x t) hb hm
    ⟨ha.measurable,ha.positive,ha.integrable,hd⟩

end VectorScale

end Kpz.Profile.Cut.JointRows
