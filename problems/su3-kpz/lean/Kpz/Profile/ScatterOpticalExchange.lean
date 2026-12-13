import Kpz.Profile.SharpPhysical
import Kpz.Profile.ScatterOpticalLocalInterval

/-!
# The current spectra of the exchange chain

The susceptibility-normalized total current and the current through
one bond have different powers at zero frequency. Their coefficients
and the joint law are fixed by the same profile. Both convergence
statements for compact tests admit a power remainder when the test
is continuously differentiable.
-/
noncomputable section
open Matrix Filter Set MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile
open Kpz.Setting Kpz.Rows Kpz.Fibre Kpz.Transport Optical

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- The integrated current spectra at zero momentum and at a single
bond, with the exact leading coefficients and power remainders. -/
theorem exchange_optical (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) :
    ∃ G : ℝ → ℝ, StrongLimit q G ∧
      0 < coefficient G ∧
      Tendsto (fun v : ℝ => v^(-2/3:ℝ)*(Ik q 0).real (Icc (-v) v))
        (𝓝[>] 0) (𝓝 (3*coefficient G)) ∧
      (∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ v : ℝ, 0 < v →
        |v^(-2/3:ℝ)*(Ik q 0).real (Icc (-v) v) - 3*coefficient G| ≤ C*v^η) ∧
      0 < localCoefficient G ∧
      Tendsto (fun v : ℝ => v^(-4/3:ℝ)*(localCurrent hH h0 ht).real (Icc (-v) v))
        (𝓝[>] 0) (𝓝 (3/2*localCoefficient G)) ∧
      (∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ v : ℝ, 0 < v → v ≤ 1 →
        |v^(-4/3:ℝ)*(localCurrent hH h0 ht).real (Icc (-v) v) -
          3/2*localCoefficient G| ≤ C*v^η) := by
  obtain ⟨G,h,_⟩ := exchange_limit hd hH h0 ht
  obtain ⟨hD,hw⟩ := h.optical_zero hd hH h0 ht
  obtain ⟨hL,hl⟩ := h.local_interval_limit hd hH h0 ht
  exact ⟨G,h,hD,hw,h.optical_zero_rate hd hH h0 ht,hL,hl,h.local_interval hd hH h0 ht⟩

/-- The current through one bond and the current at every rescaled
momentum converge against compactly supported continuous tests. -/
theorem exchange_current_laws (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) :
    ∃ (G : ℝ → ℝ) (P : ProbabilityMeasure ℝ), StrongLimit q G ∧ FrequencyLaw G P ∧
      (∀ {ι : Type*} {l : Filter ι} {v k : ι → ℝ} {κ : ℝ},
        Tendsto v l (𝓝[>] 0) → Tendsto (fun i => k i/(v i)^(2/3:ℝ)) l (𝓝 κ) →
        ∀ {f : ℝ → ℝ}, Continuous f → HasCompactSupport f →
          Tendsto (fun i => (v i)^(-2/3:ℝ)*(∫ w, f (w/v i) ∂Ik q (k i))) l
            (𝓝 (∫ y, f y ∂joint G P κ))) ∧
      (∀ {f : ℝ → ℝ}, Continuous f → HasCompactSupport f →
        Tendsto (fun v : ℝ => v^(-4/3:ℝ)*(∫ w, f (w/v) ∂localCurrent hH h0 ht))
          (𝓝[>] 0) (𝓝 (∫ y, f y ∂localLimit G))) ∧
      (∃ η : ℝ, 0 < η ∧ ∀ {f : ℝ → ℝ}, ContDiff ℝ 1 f → HasCompactSupport f →
        ∃ C : ℝ, 0 < C ∧ ∀ k v : ℝ, 0 < v → v ≤ 1 → |k| ≤ Real.pi →
          |v^(-2/3:ℝ)*(∫ w, f (w/v) ∂Ik q k) -
            ∫ y, f y ∂joint G P (k/v^(2/3:ℝ))| ≤ C*v^η) ∧
      (∃ η : ℝ, 0 < η ∧ ∀ {f : ℝ → ℝ}, ContDiff ℝ 1 f → HasCompactSupport f →
        ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 0 < v → v ≤ 1 →
          |v^(-4/3:ℝ)*(∫ w, f (w/v) ∂localCurrent hH h0 ht) -
            ∫ y, f y ∂localLimit G| ≤ C*v^η) := by
  obtain ⟨G,P,h,hp,_⟩ := exchange_frequency hd hH h0 ht
  exact ⟨G,P,h,hp,fun hv hk => h.joint_limit hd hH h0 ht hp hv hk,
    h.local_limit hd hH h0 ht,h.joint_rate hd hH h0 ht hp,h.local_rate hd hH h0 ht⟩

end Kpz.Profile
