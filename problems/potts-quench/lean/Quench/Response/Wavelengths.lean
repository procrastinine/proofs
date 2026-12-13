module

public import Quench.Response.Mass
public import Quench.Response.TimeLaplace

/-!
# Determining the metric from a finite set of wave vectors

In a frame with drift q and velocity matrix A, write M = AAᵀ - qqᵀ.
The transformed experiment sees a Stieltjes transform at the argument
z² + kᵀ M k + 2 i z q·k. Its mass measure includes the Fourier normalization.
-/

@[expose] public section
noncomputable section

open MeasureTheory Complex Finset
open scoped NNReal

namespace Quench

/-- The matrix of the quadratic form is symmetric and nonnegative.
Allowing zero directions does not affect the inverse argument. -/
structure Geometry (ι : Type*) [Fintype ι] where
  drift : ι → ℝ
  form : ι → ι → ℝ
  symmetry : ∀ i j, form i j = form j i
  nonneg : ∀ k : ι → ℝ, 0 ≤ ∑ i, ∑ j, k i * k j * form i j

namespace Geometry

variable {ι : Type*} [Fintype ι]

def frequency (g : Geometry ι) (k : ι → ℝ) := ∑ i, k i * g.drift i

def metric (g : Geometry ι) (k : ι → ℝ) := ∑ i, ∑ j, k i * k j * g.form i j

def argument (g : Geometry ι) (z : ℝ) (k : ι → ℝ) : ℂ :=
  ↑(z ^ 2 + g.metric k) + ↑(2 * z * g.frequency k) * I

/-- The observed quantity at positive Laplace parameter z is z times
the time Laplace transform of the measured loss. -/
def sample (g : Geometry ι) (μ : Measure ℝ≥0) (z : ℝ) (k : ι → ℝ) : ℂ :=
  stieltjes μ (g.argument z k)

theorem background (g : Geometry ι) (μ : Measure ℝ≥0) (z : ℝ) :
    g.sample μ z 0 = ↑(calibration μ (z^2)) := by
  rw [sample, ← stieltjes_real]
  simp [argument, metric, frequency]

theorem positive (g : Geometry ι) {z : ℝ} (hz : 0 < z) (k : ι → ℝ) :
    0 < (g.argument z k).re := by
  simp only [argument, add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, mul_zero,
    zero_mul, sub_zero, add_zero]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hz) (g.nonneg k)

variable {g g' : Geometry ι} {μ ν : Measure ℝ≥0} {z c : ℝ}

theorem recover_at (hμ : Integrable (fun a : ℝ≥0 => (1 + (a : ℝ))⁻¹) μ)
    (hne : μ ≠ 0) (hz : 0 < z) {k : ι → ℝ} (he : g.sample μ z k = g'.sample μ z k) :
    g.frequency k = g'.frequency k ∧ g.metric k = g'.metric k := by
  have h : g.argument z k = g'.argument z k :=
    stieltjes_injective hμ hne (g.positive hz k) (g'.positive hz k) he
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [argument] at hr hi
  exact ⟨hi.resolve_right hz.ne', hr⟩

variable [DecidableEq ι]

def direction (c : ℝ) (i : ι) (j : ι) := if i = j then c else 0

theorem along (g : Geometry ι) (c : ℝ) (i : ι) :
    g.frequency (direction c i) = c * g.drift i ∧
      g.metric (direction c i) = c^2 * g.form i i := by
  simp [frequency, metric, direction, ite_mul, mul_ite, sq]

theorem across (g : Geometry ι) (c : ℝ) (i j : ι) :
    g.metric (direction c i + direction c j) =
      c^2 * (g.form i i + g.form j j + 2 * g.form i j) := by
  simp only [metric, Pi.add_apply, add_mul, mul_add, sum_add_distrib]
  simp [direction, ite_mul, mul_ite]
  rw [g.symmetry j i]
  ring

/-- A choice of one vector on each coordinate axis and one for each unordered pair. -/
def Probes (c : ℝ) (k : ι → ℝ) : Prop :=
  (∃ i, k = direction c i) ∨
    (∃ i j, i ≠ j ∧ k = direction c i + direction c j)

theorem recover_geometry (hμ : Integrable (fun a : ℝ≥0 => (1 + (a : ℝ))⁻¹) μ)
    (hne : μ ≠ 0) (hz : 0 < z) (hc : 0 < c)
    (he : ∀ k, Probes c k → g.sample μ z k = g'.sample μ z k) :
    g = g' := by
  have h (i : ι) := recover_at hμ hne hz (he _ (.inl ⟨i, rfl⟩))
  have hd : g.drift = g'.drift := by
    ext i
    have hi := (h i).1
    rw [(g.along c i).1, (g'.along c i).1] at hi
    exact mul_left_cancel₀ hc.ne' hi
  have hdiag (i : ι) : g.form i i = g'.form i i := by
    have hi := (h i).2
    rw [(g.along c i).2, (g'.along c i).2] at hi
    exact mul_left_cancel₀ (pow_ne_zero _ hc.ne') hi
  have hm : g.form = g'.form := by
    ext i j
    by_cases hij : i = j
    · subst j; exact hdiag i
    have hp := (recover_at hμ hne hz (he _ (.inr ⟨i, j, hij, rfl⟩))).2
    rw [across, across, hdiag i, hdiag j] at hp
    have hp' := mul_left_cancel₀ (pow_ne_zero _ hc.ne') hp
    linarith
  cases g
  cases g'
  congr

omit [DecidableEq ι] in
theorem recover_mass (hμ : Integrable (fun a : ℝ≥0 => (1 + (a : ℝ))⁻¹) μ)
    (hν : Integrable (fun a : ℝ≥0 => (1 + (a : ℝ))⁻¹) ν)
    (he : ∀ s : ℝ, 0 < s → g.sample μ s 0 = g'.sample ν s 0) : μ = ν := by
  apply calibration_ext hμ hν
  intro s hs
  have h := he (Real.sqrt s) (Real.sqrt_pos_of_pos hs)
  rw [background, background, Real.sq_sqrt hs.le] at h
  exact Complex.ofReal_injective h

/-- Equality of the uniform trace in transform variables and a finite set of
additional readings at one damping parameter determine all readings. -/
theorem finite_wavelengths (hμ : Integrable (fun a : ℝ≥0 => (1 + (a : ℝ))⁻¹) μ)
    (hν : Integrable (fun a : ℝ≥0 => (1 + (a : ℝ))⁻¹) ν) (hne : μ ≠ 0)
    (hz : 0 < z) (hc : 0 < c)
    (h0 : ∀ s : ℝ, 0 < s → g.sample μ s 0 = g'.sample ν s 0)
    (he : ∀ k, Probes c k → g.sample μ z k = g'.sample ν z k) :
    μ = ν ∧ g = g' ∧ ∀ s k, g.sample μ s k = g'.sample ν s k := by
  have hm := recover_mass hμ hν h0
  subst ν
  have hg := recover_geometry hμ hne hz hc he
  subst g'
  exact ⟨rfl, rfl, fun _ _ => rfl⟩

end Geometry
end Quench
end
