module

public import Quench.Three.Spin.Limits

/-!
# Positive two-state spectra in the two orientations

The measurement and its transpose can have different spectra.
Only the positivity, damping and exchange of the two spectra are
needed for continuation away from the lattice contact.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic

open Real Modular

structure DampedTable (v : Weights) : Prop where
  nonneg : ∀ p, 0 ≤ v p
  summable : ∀ a : ℝ, 0 < a → Summable (damping v a)

structure Rotatable (v : Weights) (w : ℕ → Weights) (u : ℝ) : Prop where
  nonneg : ∀ p, 0 ≤ v p
  nonneg_rot : ∀ j p, 0 ≤ w j p
  vacuum : ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 1 ≤ H →
    ∀ s : Finset Label, (∀ a ∈ s, energy a ≤ H) →
      ∑ a ∈ s, v (origin,a) ≤ C * (1+H)^u
  damped : ∀ a : ℝ, 0 < a → Summable (damping v a)
  damped_rot : ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ,
    Summable (damping (w j) (a/(j+1))) ∧
      (∑' p, damping (w j) (a/(j+1)) p) ≤ C * exp (C*j)
  exchange : ∀ (j : ℕ) (r θ σ : ℝ), 0 < r → r < 2*π*(j+1) →
    0 < θ → θ < 2*π → σ = 1 ∨ σ = -1 →
      series v (↑(2*π*(j+1)-r:ℝ)) r θ =
        ↑(exp ((2*π/15) * (1/(j+1) - (j+1)))) *
          series (w j) (↑((2*π-θ)/(j+1):ℝ)) (↑(θ/(j+1):ℝ)) (↑(σ*r/(j+1):ℝ))


variable {v : Weights} {w : ℕ → Weights} {u : ℝ}

theorem Rotatable.direct (h : Rotatable v w u) : DampedTable v :=
  ⟨h.nonneg,h.damped⟩

theorem Rotatable.rotated (h : Rotatable v w u) (j : ℕ) : DampedTable (w j) := by
  refine ⟨h.nonneg_rot j,fun a ha => ?_⟩
  obtain ⟨_,_,ht⟩ := h.damped_rot (a*(j+1)) (by positivity)
  simpa only [mul_div_cancel_right₀ _ (show (j:ℝ)+1 ≠ 0 by positivity)] using (ht j).1

theorem Control.rotatable (h : Control w u) : Rotatable (w 0) w u := by
  refine ⟨h.nonneg 0,h.nonneg,h.vacuum,fun a ha => ?_,h.damped,h.exchange⟩
  simpa using ((h.damped a ha).choose_spec.2 0).1

end Quench.Potts.Three.Magnetic
