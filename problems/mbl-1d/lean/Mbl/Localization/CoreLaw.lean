module

public import Mbl.Localization.RemoteChange
public import Mbl.Probability.Subsystem

/-!
# Random spectral products on embedded finite cores

A finite collection of sites can be selected from an ambient field
law on any set of sites. For a fixed core the bound on bad spectral
products remains valid inside events determined by the exterior.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Finset Matrix MeasureTheory
open scoped ENNReal

open Mbl.Jacobi Mbl.Probability

namespace Extension

variable {I J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]
    {A : Matrix I I ℝ} {M ρ β s η : ℝ}

/-- Exponential rate for a bad spectral product on a finite core. -/
def productRate (M ρ β s η : ℝ) := productBase (M + 1) ρ β s * η ^ (s * β)

theorem productRate_nonneg (hM : 0 ≤ M) (hρ : 0 ≤ ρ) (hsβ : s < β) (hη : 0 ≤ η) :
    0 ≤ productRate M ρ β s η := by
  have ht := one_le_tailCost hρ hsβ
  unfold productRate productBase
  positivity

theorem product_rate_bound {ν : Measure (I → ℝ)} [IsProbabilityMeasure ν]
    (ha : A.IsHermitian) (hν : ∀ i, ConditionalBound ν i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hsβ : s < β) (hβ : β ≤ 1)
    (hM : 0 ≤ M) (hη : 0 < η) :
    ν {x | SmallProduct ha (M + 1) (η ^ Fintype.card I) x} ≤
      ENNReal.ofReal (productRate M ρ β s η ^ Fintype.card I) := by
  refine (smallProduct_exponential ha hν hρ hs hsβ hβ (by positivity)
    (pow_pos hη _)).trans_eq ?_
  rw [productRate, powerLaw, mul_pow, ← Real.rpow_natCast_mul hη.le,
    mul_comm ((Fintype.card I : ℕ) : ℝ), Real.rpow_mul_natCast hη.le]

variable {μ : Measure (J → ℝ)} [IsFiniteMeasure μ]

/-- The spectral product estimate inside an arbitrary exterior event,
with the same price as in the unrestricted law. -/
theorem core_inter (e : I ↪ J) (ha : A.IsHermitian)
    (hμ : ∀ i, ConditionalBound μ (e i) (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hsβ : s < β) (hβ : β ≤ 1)
    (hM : 0 ≤ M) (hη : 0 < η) {B : Set (J → ℝ)} (hB : MeasurableSet B)
    (hfix : ∀ x i t, Function.update x (e i) t ∈ B ↔ x ∈ B) :
    μ ({x | SmallProduct ha (M + 1) (η ^ Fintype.card I) (x ∘ e)} ∩ B) ≤
      ENNReal.ofReal (productRate M ρ β s η ^ Fintype.card I) * μ B := by
  exact subsystem_bound e hμ hρ (hs.trans hsβ.le) hB hfix
    (S := {x | SmallProduct ha (M + 1) (η ^ Fintype.card I) x})
    (fun _ _ hν => product_rate_bound ha hν hρ hs hsβ hβ hM hη)

end Extension

end Mbl.Localization
