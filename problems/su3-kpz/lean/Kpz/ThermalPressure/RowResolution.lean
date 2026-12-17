import Kpz.ThermalPressure.RowVariance

/-!
# Absolute moment recovery from finite-time tests of the thermal fusion relation
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


namespace RowSum

variable {M : ℝ} {C : Cutoff} {i j : RowIndex d}

open scoped ComplexConjugate
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {a b c : Ω → ℂ} {L K : ℝ}

open PhaseEnergy Finset
variable {F : RowIndex d → Ω → ℂ → ℂ} {R D T B : ℝ}

variable {P W X Y : Family d} {r p q : ℕ} {J : ℂ} {A : ℝ}
attribute [local irreducible] stripPhase

open ThermalHierarchy
variable {site : RowIndex d} {c : Flows}

/-- The microscopic comparison is only needed for the sine of a linear
combination of commuting frequencies and the band. -/
def SineComparison (μ : Measure Ω) (F : RowIndex d → Ω → ℂ → ℂ) (site : RowIndex d)
    (c : Flows) (P W : Family d) (r : ℕ) (C : Cutoff) (M T δ ε : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0:ℝ) δ⁻¹, ∀ Z : Jet.Test Ω,
    (∀ w, Z.z w = Real.sin (t * deviation F site c P W r C M w)) →
    |sumTest C M (discrepancy μ Z F P W r T)| ≤ ε

def resolutionPrice (μ : Measure Ω) (site : RowIndex d) (c : Flows)
    (M A E K D T B L U δ ε : ℝ) (J : ℂ) (r m : ℕ) :=
  μ.real Set.univ * δ + momentPrice μ d r c M B U / (δ*2^m) +
    m*(π^2/4*(budget μ site c M A E K D T B L J r + ε))

/-- No pointwise fusion or phase regularity at the edge of the strip is
required. The depth m is free and no inverse interval mass is implicit. -/
theorem resolution (hk : KernelIdentity site P W c r) (hs : WeightLaw P W r J)
    {Ω : Type*} [MeasurableSpace Ω] :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ {μ : Measure Ω} [IsFiniteMeasure μ], ∀ ⦃A : ℝ⦄, Shape P W r J A →
    ∀ {F : RowIndex d → Ω → ℂ → ℂ} {M R D T B L K U δ ε : ℝ} {C : Cutoff},
      Window μ F M R D T B → MaskStep C K → width site ≤ M → 2 ≤ M →
      1 ≤ L → (2/L)*B ≤ D^2 → 0 ≤ U → BandBound M U r (bandDensity P W r C M) →
      0 < δ → SineComparison μ F site c P W r C M T δ ε → ∀ m : ℕ,
      Integrable (deviation F site c P W r C M) μ ∧
      (∫ w, |deviation F site c P W r C M w| ∂μ) ≤
        resolutionPrice μ site c M A E K D T B L U δ ε J r m := by
  obtain ⟨E,hE,he⟩ := recovery (Ω:=Ω) hk hs
  refine ⟨E,hE,?_⟩
  intro μ _ A ha F M R D T B L K U δ ε C hw hc hm hm' hl hd hu hb hδ hf m
  obtain ⟨h₁,h₂,h₃⟩ := hw.variance c (active hm) hu hm' hb
  have hi := deviation_integrable hw.regular hs C hm' site c
  have h₄ (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) δ⁻¹) :
      |∫ w, (SineTest.probe h₁ t).z w * deviation F site c P W r C M w ∂μ| ≤
        budget μ site c M A E K D T B L J r + ε := by
    let Z := SineTest.probe h₁ t
    have ho := he ha hw hc hm hl hd Z
    have ht' := hf t ht Z (fun _ => rfl)
    rw [deviation_pair hw.regular hs _ C hm']
    have hid (a b c : ℝ) : a-c = (a-b-c)+b := by ring
    rw [hid _ (sumTest C M (discrepancy μ Z F P W r T))]
    exact (abs_add_le _ _).trans (add_le_add ho ht')
  refine ⟨hi,(SineTest.moment h₁ hi h₂ hδ m h₄).trans ?_⟩
  exact add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right h₃ (by positivity))) le_rfl

end RowSum

end Kpz.ThermalPressure
