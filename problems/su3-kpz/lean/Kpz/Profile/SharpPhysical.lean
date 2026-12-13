import Kpz.Profile.SharpGrowth
import Kpz.Profile.JetSolution
import Kpz.Profile.LimitProfile
import Kpz.Profile.WaveMoments
import Kpz.Profile.WaveFrequencyLimit
import Kpz.LaxFamily.Exists

/-!
# The exchange chain at product trace

For any dimension at least two and any nonzero traceless Hermitian
charge, the swap Hamiltonian determines the profile and the two
current bounds. The same profile gives the moments of the charge
response, the variance measured across one bond and the optical
coefficient.
-/

noncomputable section
open Real Matrix MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Kpz.Profile
open Kpz.Setting Kpz.Rows Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {G : ℝ → ℝ}

open Kpz.LaxFamily Scatter.Cell Kpz.Experiment Kpz.CurrentBound

/-- The profile obtained by approximating the joint law of the physical
rows by the finite classical scattering calculation. -/
theorem exchange_profile [NeZero (d-1)]
    (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) :
    ProfileResult q (Cut.normalizedProbe q) smoothCutoff := by
  obtain ⟨S,hS,hP,_⟩ := permLaxFamilyExists d hd
  obtain ⟨κ,hκ,J,hJ⟩ := Cut.exists_physical hS hP hH h0 ht
  have hr := (J.continuation hH ht).harmonic hJ hP ht
  exact profile_of_finite_products hd hH h0 ht (hr.derivative hd hH ht h0 _)

/-- There is a unique limit for the normalized waves. -/
theorem exchange_limit (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) :
    ∃! G, StrongLimit q G := by
  let : NeZero (d-1) := ⟨by omega⟩
  obtain ⟨_,G,_,hg,_⟩ := exchange_profile hd hH h0 ht
  exact ⟨G,hg,fun _ h => h.unique hg⟩

/-- Both current inequalities have exponent two thirds. -/
theorem exchange_current (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) :
    SharpCurrent q := by
  obtain ⟨_,hg,_⟩ := exchange_limit hd hH h0 ht
  exact hg.sharp_current hd hH h0 ht

theorem SharpCurrent.growth (h : SharpCurrent q) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) :
    ∃ C c δ : ℝ, 0 < C ∧ 0 < c ∧ 0 < δ ∧
      ∀ (k t : ℝ), 1 ≤ t → (∫ w, kernT t w ∂Ik q k) ≤ C * t^(4/3:ℝ) ∧
        (Dk k * t^(2/3:ℝ) ≤ δ → c * t^(4/3:ℝ) ≤ ∫ w, kernT t w ∂Ik q k) := by
  obtain ⟨C,c,δ,hC,hc,hδ,hu,hl⟩ := h
  exact ⟨4*(3*C+2),11/12*c,δ,by positivity,by positivity,hδ,fun k _ ht' =>
    ⟨hu.growth hC.le hH h0 ht k ht',hl.growth ht'⟩⟩

/-- The same function determines the response at the critical spatial
scale, all the spatial moments through order two and the variance in
the two-measurement experiment. -/
theorem exchange_transfer (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) :
    ∃ G : ℝ → ℝ, StrongLimit q G ∧
      TendstoLocallyUniformly (fun N p : ℝ => chargeCos q (p / N^2) (N^3)) (response G) atTop ∧
      0 < G 0 ∧ Tendsto (fun t : ℝ => clockMoment q t / t^(4/3:ℝ)) atTop (𝓝 (2*G 0)) ∧
      (∀ ℓ : ℝ, 0 < ℓ → ℓ < 2 → 0 < momentCoefficient G ℓ ∧
        Tendsto (fun t : ℝ => (∑' x : ℤ, |(x:ℝ)|^ℓ * ct q t x) / t^(2*ℓ/3))
          atTop (𝓝 (momentCoefficient G ℓ))) ∧
      0 < chi q * momentCoefficient G 1 ∧
      Tendsto (fun t : ℝ => ProbabilityTheory.variance (fun j : ℝ => j / t^(1/3:ℝ))
        (transferLaw hH h0 ht |t| (abs_nonneg t) : Measure ℝ)) atTop
        (𝓝 (chi q * momentCoefficient G 1)) := by
  obtain ⟨G,h,_⟩ := exchange_limit hd hH h0 ht
  exact ⟨G,h,h.response_locally_uniform hd hH h0 ht,h.zero_pos hd hH h0 ht,
    h.clockMoment_tendsto hd hH h0 ht,fun _ hl hu =>
    ⟨h.momentCoefficient_pos hd hH h0 ht hl hu,h.moment_tendsto hd hH h0 ht hl hu⟩,
    mul_pos (chi_pos hH h0) (h.momentCoefficient_pos hd hH h0 ht one_pos (by norm_num)),
    h.transfer_variance_tendsto hd hH h0 ht⟩

/-- The law of the rescaled frequency and the low-frequency current
coefficient are determined by that very same limit. -/
theorem exchange_frequency (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) :
    ∃ (G : ℝ → ℝ) (μ : ProbabilityMeasure ℝ), StrongLimit q G ∧ FrequencyLaw G μ ∧
      (μ : Measure ℝ).map (fun y => -y) = μ ∧
      Tendsto (rescaledFrequency hH h0 ht) (𝓝[≠] 0) (𝓝 μ) ∧
      0 < Optical.coefficient G ∧
      (∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ R : ℝ, 1 < R →
        |R^(4/3:ℝ) * Frequency.tail μ R - 3*Optical.coefficient G/2| ≤ C*R^(-η)) ∧
      (∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ k v : ℝ, 0 < v → v ≤ 1 → |k| ≤ v^(2/3:ℝ) →
        |v^(-2/3:ℝ)*(Ik q k).real (Icc (-v) v) - 3*Optical.coefficient G| ≤
          C*(v^η + (|k|/v^(2/3:ℝ))^η)) := by
  let : NeZero (d-1) := ⟨by omega⟩
  obtain ⟨_,G,_,h,_,_,_,hm,_⟩ := exchange_profile hd hH h0 ht
  obtain ⟨μ,hl,hs,hμ,hD,hr⟩ := h.frequency_limit hd hH h0 ht hm
  exact ⟨G,μ,h,hl,hs,hμ,hD,hr,h.optical_interval hd hH h0 ht hm⟩

end Kpz.Profile
