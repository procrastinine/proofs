import Kpz.ThermalPressure.UniformProfile
import Kpz.ThermalPressure.SiteMoment

/-!
# The characteristic function and the moments at a finite temperature

The uniform estimate for the variance gives the limit of the characteristic function at every
momentum (`uniform_response`) and the limits of the spatial moments of the orders `0 < ℓ ≤ 2`
(`uniform_moment`, `uniform_second`). All three limits have a power of the time as the rate.
-/

noncomputable section

open MeasureTheory Real Filter Set
open scoped Topology

namespace Kpz.ThermalPressure.Kernel
open Kpz.LaxFamily Kpz.Profile Kpz.Profile.Scatter Kpz.ThermalTransport Kpz.ThermalHierarchy
open Kpz.Yangian Pulse Matrix

variable {n d p m : ℕ} [NeZero d] [NeZero p] [NeZero m] {S : Kpz.LaxFamily.Setting n d}
  (hS : IsDefiningSU S) {site : RowIndex d}
  (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1))
  {q : Matrix (Fin d) (Fin d) ℂ} {Γ : ℝ → ℝ} {c : Flows} {β : ℝ} {v : Fin n → ℝ}

lemma dilated_square (Γ : ℝ → ℝ) (κ p : ℝ) : p^2*(κ^2*Γ (κ*p)) = dilated Γ κ p := by
  unfold dilated Kpz.Profile.response; ring

/-- The profile on the dilated line is continuous, and it is bounded together with its product with
the square of the momentum. -/
lemma dilated_bounds (hd₂ : 2 ≤ d) (hΓ : StrongLimit q Γ) (hq : qᴴ = q) (hq₀ : q ≠ 0)
    (hqt : trace q = 0) (κ : ℝ) : Continuous (fun p => κ^2*Γ (κ*p)) ∧
      ∃ C : ℝ, (∀ p, |κ^2*Γ (κ*p)| ≤ C) ∧ ∀ p, p^2*|κ^2*Γ (κ*p)| ≤ C := by
  obtain ⟨B,hB,hu⟩ := hΓ.bounded hd₂ hq hq₀ hqt
  refine ⟨continuous_const.mul (hΓ.continuous.comp (continuous_const.mul continuous_id)),
    κ^2*B+2,fun p => ?_,fun p => ?_⟩
  · rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (hΓ.nonneg _))]
    linarith [mul_le_mul_of_nonneg_left (hu (κ*p)) (sq_nonneg κ)]
  · rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (hΓ.nonneg _)),dilated_square,dilated]
    have h₁ := (abs_le.mp (hΓ.response_bounds hd₂ hq hq₀ hqt (κ*p))).1
    have h₂ : 0 ≤ κ^2*B := by positivity
    linarith

/-- **The limit of the characteristic function at a finite temperature.** The Fourier transform of
the two-point function at the time `N³` and at the momentum `p/N²`, divided by the susceptibility,
tends to the one of the trace state at the momentum `ℓp`. The error is at most `p²` times a power of
`N` for every real `p`; in particular the limit is locally uniform. -/
theorem uniform_response [NeZero (d-1)] (hd₂ : 2 ≤ d) (hΓ : StrongLimit q Γ) (hq : qᴴ = q)
    (hq₀ : q ≠ 0) (hqt : trace q = 0) (hc : Periodic.width c + 1 ≤ m)
    (hJ : flowTime hS D c β ≠ 0) (hv : v ≠ 0) :
    ∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ᶠ N : ℝ in atTop, ∀ p : ℝ,
      |(siteCharges hS D hc β hv).correlation.transform (p/N^2) (N^3) -
        Profile.response Γ (flowScale hS D c β*p)| ≤ K*p^2*N^(-η) := by
  obtain ⟨_,C,_,hC⟩ := dilated_bounds hd₂ hΓ hq hq₀ hqt (flowScale hS D c β)
  have h := Spectrum.HasRate.response (uniform_profile hS D hd₂ hΓ hq hq₀ hqt hc hJ hv)
    (siteCharges hS D hc β hv).transform hC
  have e (p : ℝ) : Profile.response (fun p => flowScale hS D c β^2*Γ (flowScale hS D c β*p)) p =
      Profile.response Γ (flowScale hS D c β*p) := by unfold Kpz.Profile.response; ring
  simpa only [e] using h

/-- **The spatial moments with a rate**, for the orders `0 < ℓ < 2`. -/
theorem uniform_moment [NeZero (d-1)] (hd₂ : 2 ≤ d) (hΓ : StrongLimit q Γ) (hq : qᴴ = q)
    (hq₀ : q ≠ 0) (hqt : trace q = 0) (hc : Periodic.width c + 1 ≤ m)
    (hJ : flowTime hS D c β ≠ 0) (hv : v ≠ 0) {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 2) :
    ∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ᶠ t : ℝ in atTop,
      |(siteCharges hS D hc β hv).correlation.moment ℓ t/t^(2*ℓ/3) -
        flowScale hS D c β^ℓ*momentCoefficient Γ ℓ| ≤ K*t^(-η) := by
  obtain ⟨hcont,C,h₁,h₂⟩ := dilated_bounds hd₂ hΓ hq hq₀ hqt (flowScale hS D c β)
  have h := Spectrum.HasRate.moment (uniform_profile hS D hd₂ hΓ hq hq₀ hqt hc hJ hv)
    (siteCharges hS D hc β hv).transform hcont h₁ h₂ hℓ hℓ'
  simp only [dilated_square] at h
  rwa [dilated_moment (flowScale_pos hS D hJ)] at h

/-- **The second moment with a rate.** Its coefficient is the value of the profile at the momentum
zero. -/
theorem uniform_second [NeZero (d-1)] (hd₂ : 2 ≤ d) (hΓ : StrongLimit q Γ) (hq : qᴴ = q)
    (hq₀ : q ≠ 0) (hqt : trace q = 0) (hc : Periodic.width c + 1 ≤ m)
    (hJ : flowTime hS D c β ≠ 0) (hv : v ≠ 0) :
    ∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ᶠ t : ℝ in atTop,
      |(siteCharges hS D hc β hv).correlation.moment 2 t/t^(4/3:ℝ) -
        flowScale hS D c β^2*(2*Γ 0)| ≤ K*t^(-η) := by
  have h := Spectrum.HasRate.second (uniform_profile hS D hd₂ hΓ hq hq₀ hqt hc hJ hv)
    (siteCharges hS D hc β hv).transform (siteCharges hS D hc β hv).symm_continuous
  simp only [mul_zero] at h
  simpa only [mul_left_comm] using h

end Kpz.ThermalPressure.Kernel
