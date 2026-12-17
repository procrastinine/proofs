import Kpz.ModeExclusion.GaugeCarrierIdentity
import Kpz.Profile.ScatterClassicalLimit

/-!
# Uniform costs of short translations in time and space
-/

noncomputable section
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Shear
open Scatter Scatter.Cell Cut Contact Contact.Scales Optical

variable {d n : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {N x t Z : ℝ} {G : ℝ → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]

open Kpz.Profile.UniformColour.Certificate.Clock

lemma phase_time_bound (hg : StrongLimit q G) (hd : 2 ≤ d)
    (hh : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℝ in atTop, ∀ s ∈ Icc (0:ℝ) 1,
      2 * phaseMean q N (4*s) 1 ≤ D := by
  let _ : NeZero (d-1) := ⟨by omega⟩
  obtain ⟨m,b,C,hb,hC,hr,_⟩ := hg.classical_phase hd hh h₀ ht smoothCutoff
  let A := (∫ p, |G p|) / π
  have hA : 0 ≤ A := div_nonneg (integral_nonneg fun _ => abs_nonneg _) pi_pos.le
  refine ⟨4+A+2*(C*6^m),by positivity,?_⟩
  filter_upwards [hr,eventually_ge_atTop 1] with N hN hn
  intro s hs
  have he := hN (4*s) 1
  rw [scaledGamma_one,abs_one] at he
  have hl : |4*s| ≤ 4 := by rw [abs_le]; constructor <;> linarith [hs.1,hs.2]
  have hu : C * (1+|4*s|+1)^m * N^(-b) ≤ C*6^m := by
    refine (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hn (neg_nonpos.mpr hb.le))).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hC.le
  have hh' : gamma G (4*s) ≤ A :=
    (le_abs_self _).trans (gamma_bound (hg.integrable hd hh h₀ ht) _)
  linarith [(le_abs_self _).trans (he.trans hu)]

lemma time_cost (hg : StrongLimit q G) (hd : 2 ≤ d)
    (hh : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) (J : JointRows hS q Q κ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℝ in atTop, ∀ s ∈ Icc (0:ℝ) 1,
    Integrable (cutDensity (signalPhase (movingTarget J N s)) 1) (brillouin ⊗ₘ κ) ∧
    cutVariance N κ (signalPhase (movingTarget J N s)) 1 ≤ D := by
  obtain ⟨D,hD,h⟩ := phase_time_bound hg hd hh h₀ ht
  refine ⟨D,hD,?_⟩
  filter_upwards [h] with N hN
  intro s hs
  obtain ⟨hi,he⟩ := loss_integral J hd hh h₀ ht N (4*s) 1
  rw [cutVariance,time_eq,integral_const_mul,mul_div_assoc,he]
  exact ⟨hi.const_mul _,hN s hs⟩

lemma space_cost (hg : StrongLimit q G) (hd : 2 ≤ d)
    (hh : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) (J : JointRows hS q Q κ) (Z : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℝ in atTop,
    Integrable (chord N Z) (brillouin ⊗ₘ κ) ∧
    cutVariance N κ (offset (Z*N^2)) 1 ≤ D := by
  let _ : NeZero (d-1) := ⟨by omega⟩
  have he := (hg.classical_phase hd hh h₀ ht smoothCutoff).physical_tendsto Z 0
  rw [scaledGamma_zero,add_zero] at he
  refine ⟨|Z|+1,by positivity,?_⟩
  filter_upwards [he.eventually (gt_mem_nhds (show |Z|/2 < (|Z|+1)/2 by linarith))] with N hN
  obtain ⟨hi,hi'⟩ := loss_integral J hd hh h₀ ht N Z 0
  unfold cutVariance
  change Integrable (chord N Z) (brillouin ⊗ₘ κ) ∧ (∫ w, chord N Z w ∂brillouin ⊗ₘ κ) / N^2 ≤ _
  rw [chord_eq J,integral_const_mul,mul_div_assoc,hi']
  exact ⟨hi.const_mul _,by linarith⟩

end Kpz.Profile.Gauge.Shear
