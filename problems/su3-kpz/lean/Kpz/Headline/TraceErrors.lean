import Kpz.Profile.JetTest
import Kpz.Profile.JetReciprocity

/-!
# Defect bounds for the finite lattice comparison

For each width comparison the harmonic defect is tested against
bounded functions of the spectral variables. Only the momentum
annulus and the string lengths in this definition are required.
-/

noncomputable section

open Real Matrix MeasureTheory ProbabilityTheory

namespace Kpz.Headline.Static.Comparison
open Kpz.Profile Kpz.Profile.Cut Kpz.Transport Kpz.LaxFamily

variable {Y : Type*} [MeasurableSpace Y] {κ : Kernel ℝ Y} [IsMarkovKernel κ]
  {d n : ℕ} [NeZero d] {S : Setting n d} {hS : IsDefiningSU S}
  {Q q : Matrix (Fin d) (Fin d) ℂ}

/-- The coefficient excludes the explicit dimension and momentum factors. -/
def Errors (J : JointRows hS q Q κ) (c e N M : ℝ) : Prop :=
  ∀ᵐ k ∂brillouin, e^16/(2*N^2) ≤ |k| → |k| ≤ M/N^2 →
    ∀ (Z : Jet.Test Y) (a : Jet.Plane d) (n : ℕ),
      e*N/2 ≤ (n:ℝ)+1 → (n:ℝ)+1 ≤ N/e^21 → ∀ u,
        |(J.response k Z).defect a n u| ≤ c*d*Dk k^2*((n:ℝ)+1+|u|)^2

end Kpz.Headline.Static.Comparison
