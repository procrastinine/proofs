import Kpz.Profile.WaveNarrow
import Kpz.Profile.WaveGlobal
import Kpz.Profile.ScatterFrequencyLaw

/-!
# The physical rapidity cutoff from the Green estimate

The finite marked law for the first Green coefficient is concentrated
near width N raised to the power 1 minus α. Its normalized row
multipliers give the compact approximation at every small exponent α.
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

def frequency_sample (J : JointRows hS q Q κ) {X : Type*} [MeasurableSpace X]
    (w : SignedDistribution X d α H N) (hs : SamplesFrequency w C)
    (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0)
    (hb : UniformBounds C d B) (hc : Constants d B L H)
    (hm : 4 ≤ N^(1-α)) (hn : 4 ≤ N) (hl : 1 ≤ log (2*N))
    (h₁ : ∀ᵐ k ∂brillouin, |k| ≤ N^(-2+1/10:ℝ) → J.Derivative C L (N^(1-α)) N k)
    (h₂ : ∀ᵐ k ∂brillouin, |k| ≤ N^(-2+1/10:ℝ) → J.Derivative C L N N k) :
    GlobalSample X Ω hS q Q α H N where
  toSignedDistribution := w
  κ := κ
  markov := inferInstance
  spectrum := J.spectrum
  F := J.narrow w
  measurable := J.narrow_measurable w
  unit := J.narrow_unit w
  diagonal := J.field_diagonal w.i w.v
  moments := by
    filter_upwards [J.regular_ae hh ht hq,h₁,h₂] with k hk h₁' h₂' hu
    exact ⟨_,_,_,truncation hk hb hc hm hn hl (h₁' hu) (h₂' hu) w hs⟩

theorem DerivativeEstimate.globalProducts [NeZero (d-1)]
    (h : J.DerivativeEstimate C) (hb : UniformBounds C d B)
    (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0) :
    GlobalProducts (Cell.Frequency.Mark d) Ω hS q := by
  obtain ⟨L,hL,h⟩ := h
  obtain ⟨H,hH,hc⟩ := Constants.exists_ge d B hL (max (12*d*B) (Casimir.lengthConstant d))
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp hH
  refine ⟨Q,J.normalized,fun α ha ha' => ⟨H,h₄,?_⟩⟩
  filter_upwards [h,eventually_ge_atTop (4:ℝ),eventually_ge_atTop (exp 1),
    (tendsto_rpow_atTop (by linarith : 0 < 1-α)).eventually_ge_atTop 4]
    with N hN hn hn' hm
  have hl : 1 ≤ log (2*N) := (le_log_iff_exp_le (by positivity)).mpr (by linarith)
  have hm' : N^(1-α) ≤ N := Real.rpow_le_self_of_one_le (by linarith) (by linarith)
  have hp : 0 ≤ N := by linarith
  exact ⟨J.frequency_sample (Frequency.distribution hb hm hp h₃)
    (Frequency.samples hb hm hp h₃) hh ht hq hb hc hm hn hl
    (hN _ hm hm') (hN _ hn le_rfl)⟩

end JointRows

end Kpz.Profile.Cut
