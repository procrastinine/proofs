module

public import Mbl.Localization.Sectors

/-!
# Fixed-strength localization with conserved spins

At any specified mobile site the probability estimate is uniform over
all values of the conserved spins. It involves the number of possible
local restrictions of the Hamiltonian and does not involve the number
of sectors. The system allows arbitrary interactions of the conserved
spins as well as their couplings to mobile occupations and exchanges.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix MeasureTheory Mbl.Memory Mbl.Memory.Ising Mbl.Probability
open scoped ENNReal Matrix.Norms.L2Operator

namespace Sector

variable {I Ω α : Type*} [DecidableEq I] [Fintype I]
    {p : I → ℤ} {A : Ω → Matrix I I ℝ} {K R : ℕ}
    {M t ρ β s : ℝ} {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ]

/-- Uniform memory and polarization in all sectors under a geometric
bound on the number of distinct compressed backgrounds. -/
theorem simultaneous [DecidableEq Ω] [Fintype Ω] [Nonempty Ω]
    (hpat : PatternBound p A K)
    (hμ : ∀ k, ConditionalBound μ k (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hsβ : s < β)
    (hp : Function.Injective p) (ha : ∀ τ, PathMatrix p (A τ))
    (hA : ∀ τ, (A τ).IsHermitian)
    (ht : 0 < t) (ht' : t ≤ 1) (h : ∀ τ, Hopping (A τ) (t ^ 2))
    (hb : K * failureRate ρ β s t < 1) (hd : decayRate M t < 1 / 17)
    (hm : ∀ᵐ x ∂μ, ∀ τ, DiagonalBound (A τ) x M) (i : I) :
    let b := K * failureRate ρ β s t
    μ {x | ¬ Localized hp ha hA x i (decayRate M t)} ≤ ENNReal.ofReal (4 * b / (1 - b)) := by
  refine (measure_mono ?_).trans (hpat.anderson hμ hρ hs hsβ hp ha ht ht' h hb hm i)
  intro x hx
  by_contra hn
  exact hx (localized_of_modes hp ha hA x
    (fun τ => by_contra fun he => hn ⟨τ, modeBasis (hA τ) x, he⟩)
    (decayRate_nonneg _ ht.le) hd)

variable [DecidableEq α] [Fintype α] [Nonempty α]
    {F : (I → α) → Matrix I I ℝ}

/-- Every site has a mobile spin and a conserved label from a finite
alphabet. The onsite potential and bond strengths may depend arbitrarily
on nearby labels. Real exchange strengths are allowed on every bond.
The exceptional probability is independent of volume. -/
theorem finite_range (hf : LocalBackground p F R)
    (hμ : ∀ k, ConditionalBound μ k (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hsβ : s < β)
    (hp : Function.Injective p) (ha : ∀ τ, PathMatrix p (F τ))
    (hA : ∀ τ, (F τ).IsHermitian)
    (ht : 0 < t) (ht' : t ≤ 1) (h : ∀ τ, Hopping (F τ) (t ^ 2))
    (hb : patternCost α R * failureRate ρ β s t < 1) (hd : decayRate M t < 1 / 17)
    (hm : ∀ᵐ x ∂μ, ∀ τ, DiagonalBound (F τ) x M) (i : I) :
    let b := patternCost α R * failureRate ρ β s t
    μ {x | ¬ Localized hp ha hA x i (decayRate M t)} ≤ ENNReal.ofReal (4 * b / (1 - b)) :=
  simultaneous (hf.patterns hp) hμ hρ hs hsβ hp ha hA ht ht' h hb hd hm i

/-- Operator and trace memory bounds in the full interacting system, for
arbitrary sector energy shifts, even if the shifts depend on the fields. -/
theorem mobile_memory (hf : LocalBackground p F R)
    (hμ : ∀ k, ConditionalBound μ k (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hsβ : s < β)
    (hp : Function.Injective p) (ha : ∀ τ, PathMatrix p (F τ))
    (hA : ∀ τ, (F τ).IsHermitian)
    (ht : 0 < t) (ht' : t ≤ 1) (h : ∀ τ, Hopping (F τ) (t ^ 2))
    (hb : patternCost α R * failureRate ρ β s t < 1) (hd : decayRate M t < 1 / 17)
    (hm : ∀ᵐ x ∂μ, ∀ τ, DiagonalBound (F τ) x M) (i : I) :
    let b := patternCost α R * failureRate ρ β s t
    let ε := Spin.spinError (decayRate M t)
    μ {x | ∃ c : (I → α) → ℝ, ¬ SpinMemory (hamiltonian F x c) (mobile (I → α) i)
      (integral hp hA x i) ε} ≤ ENNReal.ofReal (4 * b / (1 - b)) := by
  refine (measure_mono ?_).trans (finite_range hf hμ hρ hs hsβ hp ha hA ht ht' h hb hd hm i)
  rintro x ⟨c, hc⟩ he
  exact hc (he.full c)

end Sector

end Mbl.Localization
