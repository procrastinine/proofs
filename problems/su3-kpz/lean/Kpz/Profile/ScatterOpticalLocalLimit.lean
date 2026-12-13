import Kpz.Profile.ScatterOpticalLocalWave
import Kpz.Profile.ScatterOpticalJointLimit

/-!
# Local current scaling with a power remainder

After integrating over momentum the current law is the spectrum of
one bond. Its scaling limit follows directly from the time dependence
of the transfer variance. This argument gives the same uniform rate
for all compactly supported Lipschitz tests, with a constant depending
on the test.
-/
noncomputable section
open Matrix Filter Set MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile.StrongLimit
open Kpz.Setting Kpz.Rows Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum Optical

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {G : ℝ → ℝ}

theorem local_lipschitz_rate (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ {f : ℝ → ℝ}, Continuous f → HasCompactSupport f →
      ∀ {L : ℝ}, 0 ≤ L → (∀ x y, |f x-f y| ≤ L*|x-y|) →
      ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 0 < v → v ≤ 1 →
        |v^(-4/3:ℝ)*(∫ w, f (w/v) ∂localCurrent hH h0 ht) -
          ∫ y, f y ∂localLimit G| ≤ C*v^η := by
  obtain ⟨B,D,δ,hB,hD,hδ,hj,hc⟩ := h.local_comparison hd hH h0 ht
  refine ⟨δ/20,by positivity,?_⟩
  intro f hf hk L hL hl
  obtain ⟨C,hC,he⟩ := test_power hf hk hL hl hB.le hD.le δ hδ
  refine ⟨C,hC,fun v hv hv' => ?_⟩
  rw [←rescaledLocal_integral hv f hf.measurable]
  exact he (hc v hv hv').1 hj hv hv' (hc v hv hv').2

theorem local_rate (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ {f : ℝ → ℝ}, ContDiff ℝ 1 f → HasCompactSupport f →
      ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 0 < v → v ≤ 1 →
        |v^(-4/3:ℝ)*(∫ w, f (w/v) ∂localCurrent hH h0 ht) -
          ∫ y, f y ∂localLimit G| ≤ C*v^η := by
  obtain ⟨η,hη,he⟩ := h.local_lipschitz_rate hd hH h0 ht
  refine ⟨η,hη,?_⟩
  intro f hf hk
  obtain ⟨L,hL,hl⟩ := smooth_lipschitz hf hk
  exact he hf.continuous hk hL.le hl

theorem local_limit (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) {f : ℝ → ℝ}
    (hf : Continuous f) (hk : HasCompactSupport f) :
    Tendsto (fun v : ℝ => v^(-4/3:ℝ)*(∫ w, f (w/v) ∂localCurrent hH h0 ht))
      (𝓝[>] 0) (𝓝 (∫ y, f y ∂localLimit G)) := by
  obtain ⟨B,D,δ,hB,hD,hδ,hj,hc⟩ := h.local_comparison hd hH h0 ht
  have hv : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  have hu : ∀ᶠ v in 𝓝[>] (0:ℝ), TransformBound (rescaledLocal (localCurrent hH h0 ht) v) B ∧
      TransformError (rescaledLocal (localCurrent hH h0 ht) v) (localLimit G) (D*v^δ) :=
    (eventually_small hv).mono fun v hv => hc v hv.1 hv.2
  have hE : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in 𝓝[>] (0:ℝ),
      TransformError (rescaledLocal (localCurrent hH h0 ht) v) (localLimit G) ε := by
    intro ε hε
    have hh := (power_small hv hδ).const_mul D
    rw [mul_zero] at hh
    filter_upwards [hu,hh.eventually_le_const hε] with v hv h
    exact hv.2.mono h
  have hlim := compare_tendsto (μ := fun v => rescaledLocal (localCurrent hH h0 ht) v)
    (ν := fun _ => localLimit G) hf hk hB.le (hu.mono fun _ hi => hi.1)
    (Eventually.of_forall fun _ => hj) hE
  refine (tendsto_sub_nhds_zero_iff.mp hlim).congr' ?_
  filter_upwards [eventually_small hv] with v hv
  exact rescaledLocal_integral hv.1 f hf.measurable

end Kpz.Profile.StrongLimit
