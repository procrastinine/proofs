module

public import Squeezing.LayerSpectralVariance

@[expose] public section

/-!
# A single spectral line detects the absence of an off-diagonal coupling

The static susceptibility fixes the scale through the effective
stiffness. At this scale the minimum limiting power, the single-line
criterion and the absence of a mixed quadratic term are equivalent.
These conclusions apply to each positive quadratic form at its own
exact energy-matched temperature.
-/

noncomputable section
namespace Squeezing.Layer.Thermal

open RotationSpectrum Filter
open scoped Topology

variable {κ β J m r : ℝ} {A U : ℕ → ℝ}

theorem example_window : Window scale (fun n => Real.sqrt (scale.step n)) := by
  have hs := scale.small.sqrt
  rw [Real.sqrt_zero] at hs
  refine ⟨fun n => Real.sqrt_pos.mpr (scale.pos n),hs,?_⟩
  apply hs.congr'
  filter_upwards with n
  rw [eq_div_iff (Real.sqrt_pos.mpr (scale.pos n)).ne',←sq,Real.sq_sqrt (scale.pos n).le]

namespace Form

variable (F : Form)

theorem ordered (ho : Ordered (β*J) m) (hβ : 0 < β)
    (ha : ∀ n, 0 < A n) (hA : Tendsto A atTop (𝓝 β))
    (hr : 0 < r) (he : r = β*F.effective κ β) :
    RotationSpectrum.Ordered scale (F.family J κ m ha hr) := by
  constructor
  · apply ((F.defect_limit ho κ hβ hA).comp shift).congr'
    exact Eventually.of_forall fun n => (F.defect_data (Nat.succ_pos n) J κ m (ha (n+1)) hr).symm
  · have hs := scale.small.div_const (m^2)
    rw [zero_div] at hs
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun n => (F.commutator (Nat.succ_pos n) J κ ho.radius (ha (n+1)) hr).1)
      (fun n => (F.commutator (Nat.succ_pos n) J κ ho.radius (ha (n+1)) hr).2)
  · have hv := (F.variance_limit ho κ hβ ha hA).const_mul r
    rw [←he,mul_one_div,div_self hr.ne'] at hv
    exact hv
  · refine ⟨F.gapBound m r (β/2) (2*β),
      F.gapBound_pos ho.radius r (half_pos hβ) (by positivity),?_⟩
    filter_upwards [shift.eventually (temperature_band hβ hA)] with n hn
    rw [←symmetric_two]
    exact F.spectral_moment (Nat.succ_pos n) J κ ho.radius (half_pos hβ) hn.1 hn.2 hr
      2 (by decide)

theorem ratio_eq (κ : ℝ) (hβ : 0 < β) :
    F.a/F.effective κ β = 1 ↔ F.b = 0 := by
  rw [div_eq_one_iff_eq (F.effective_pos κ hβ.le).ne',effective]
  have := F.hd
  have := Dimer.nu_pos κ β
  constructor
  · intro h
    by_contra hb
    have : 0 < β*F.b^2*Dimer.nu κ β/(1+β*F.d*Dimer.nu κ β) := by positivity
    linarith
  intro hb
  simp [hb]

theorem ratio_gt (κ : ℝ) (hβ : 0 < β) (hb : F.b ≠ 0) :
    1 < F.a/F.effective κ β := by
  rw [one_lt_div (F.effective_pos κ hβ.le),effective]
  have := F.hd
  have := Dimer.nu_pos κ β
  exact sub_lt_self _ (by positivity)

theorem response (ho : Ordered (β*J) m) (hβ : 0 < β)
    (ha : ∀ n, 0 < A n) (hA : Tendsto A atTop (𝓝 β))
    (hr : 0 < r) (he : r = β*F.effective κ β) (hu : Tendsto U atTop (𝓝 0)) :
    Tendsto (fun n => (F.family J κ m ha hr n).law.power (U n))
      atTop (𝓝 (F.a/F.effective κ β)) := by
  have h := F.power_limit ho κ hβ ha hA hr hu
  rw [show β/r*F.a = F.a/F.effective κ β by
    rw [he]
    have := F.effective_pos κ hβ.le
    field_simp] at h
  exact h

theorem line_iff (ho : Ordered (β*J) m) (hβ : 0 < β)
    (ha : ∀ n, 0 < A n) (hA : Tendsto A atTop (𝓝 β))
    (hr : 0 < r) (he : r = β*F.effective κ β) :
    Line (fun n => (F.family J κ m ha hr n).law) ↔ F.b = 0 := by
  rw [←(F.ordered ho hβ ha hA hr he).line_iff,←F.ratio_eq κ hβ]
  constructor
  · rintro ⟨u,hu,ht⟩
    exact tendsto_nhds_unique (F.response ho hβ ha hA hr he hu.small) ht
  intro h
  refine ⟨_,example_window,?_⟩
  rw [←h]
  exact F.response ho hβ ha hA hr he example_window.small

def spectralTemperature (J κ β : ℝ) (n : ℕ) :=
  if 0 < F.matchedTemperature n J κ then F.matchedTemperature n J κ else β

theorem spectralTemperature_positive (J κ : ℝ) (hβ : 0 < β) (n : ℕ) : 0 < F.spectralTemperature J κ β n := by
  unfold spectralTemperature
  split <;> assumption

theorem spectralTemperature_eq (p : Calibration J κ β m) :
    ∀ᶠ n in atTop, F.spectralTemperature J κ β n = F.matchedTemperature n J κ := by
  filter_upwards [F.unique_physical p] with n hn
  exact ite_eq_left hn.1

theorem spectralTemperature_limit (p : Calibration J κ β m) :
    Tendsto (F.spectralTemperature J κ β) atTop (𝓝 β) :=
  (F.matchedTemperature_limit p).congr' ((F.spectralTemperature_eq p).mono fun _ h => h.symm)

theorem spectral_match (p : Calibration J κ β m) :
    ∀ᶠ n in atTop, Matched (F.H n J κ) (F.spectralTemperature J κ β n) := by
  filter_upwards [F.spectralTemperature_eq p,F.unique_physical p] with n he hn
  rw [he]
  exact hn

abbrev spectrum (p : Calibration J κ β m) :=
  F.family J κ m (F.spectralTemperature_positive J κ p.temperature)
    (mul_pos p.temperature (F.effective_pos κ p.temperature.le))

theorem spectrum_ordered (p : Calibration J κ β m) :
    RotationSpectrum.Ordered scale (F.spectrum p) :=
  F.ordered p.spin p.temperature _ (F.spectralTemperature_limit p) _ rfl

theorem spectrum_power (p : Calibration J κ β m) (hu : Tendsto U atTop (𝓝 0)) :
    Tendsto (fun n => (F.spectrum p n).law.power (U n)) atTop (𝓝 (F.a/F.effective κ β)) :=
  F.response p.spin p.temperature _ (F.spectralTemperature_limit p) _ rfl hu

theorem spectrum_iff (p : Calibration J κ β m) :
    Line (fun n => (F.spectrum p n).law) ↔ F.b = 0 :=
  F.line_iff p.spin p.temperature _ (F.spectralTemperature_limit p) _ rfl

end Form
end Squeezing.Layer.Thermal
