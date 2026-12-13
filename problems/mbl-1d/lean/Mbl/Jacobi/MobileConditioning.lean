module

public import Mbl.Jacobi.MobileAlmostSure
public import Mbl.Probability.Conditioning

/-!
# Spacing conditional on general random interactions

A selection of the longitudinal fields can be made inside a larger
correlated sample. Once all exterior data have been fixed, the sector
models may depend arbitrarily on those data. Only the bounds on their
geometry and on the number of sectors must be uniform.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Filter
open scoped ENNReal

namespace Mbl.Jacobi.Mobile

open Probability

variable {I Ω D Y : Type*} [Fintype I] [DecidableEq I] [Fintype Ω] [DecidableEq Ω]
    [DecidableEq D] [MeasurableSpace Y] (S : Y → Ω → Mobile I)
    {μ : Measure (D → ℝ)} [IsProbabilityMeasure μ]
    {U : (D → ℝ) → Y} (σ : I ↪ D)
    {F K κ η ρ β M s w : ℝ} {n : ℕ}

/-- Under the conditional law the number of mobile sites, their ordering
and even the Hilbert space may vary with the exterior data. -/
theorem conditioned_spacing_on
    (hu : Measurable U) (hfix : ∀ x i t, U (update x (σ i) t) = U x)
    (hn : 0 < n) (hm : ∀ᵐ y ∂μ.map U, ∀ τ, (S y τ).m ≤ n)
    (hF : 0 ≤ F) (hi : (Fintype.card I : ℝ) ≤ F ^ n)
    (hK : 1 ≤ K) (hS : (Fintype.card Ω : ℝ) ≤ K ^ n)
    (hμ : ∀ i, ConditionalBound μ (σ i) (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 < s) (hsβ : s < β) (hβ : β ≤ 1)
    (hκ : 0 < κ) (ha : ∀ᵐ y ∂μ.map U, ∀ τ, (S y τ).Active κ)
    (hη : 0 < η) (hg : ∀ᵐ y ∂μ.map U, ∀ τ π, τ ≠ π → (S y τ).Separated (S y π) η)
    (hM : 1 ≤ M) (hw : 0 < w) :
    ∀ᵐ y ∂μ.map U, condDistrib (fun x => x ∘ σ) U μ y
      {x | Cutoff (S y) M x ∧ PhysicalTest (system_hermitian (S y)) w w x} ≤
      powerLaw (uniformBase F K M ρ κ η β s ^ n) (spacingExponent β s) w := by
  have h := conditioned_selection σ hμ hρ (hs.le.trans hsβ.le) hu hfix
  filter_upwards [h,hm,ha,hg] with y hy hmy hay hgy
  exact (physical_spacing_on (S y) hy hρ hs hsβ hβ hκ hay hη hgy hM hw).trans
    (powerLaw_cost_le (S y) hn hmy hF hi hK hS hρ hs hsβ hκ hη hM hw)

theorem conditioned_spacing
    (hu : Measurable U) (hfix : ∀ x i t, U (update x (σ i) t) = U x)
    (hn : 0 < n) (hm : ∀ᵐ y ∂μ.map U, ∀ τ, (S y τ).m ≤ n)
    (hF : 0 ≤ F) (hi : (Fintype.card I : ℝ) ≤ F ^ n)
    (hK : 1 ≤ K) (hS : (Fintype.card Ω : ℝ) ≤ K ^ n)
    (hμ : ∀ i, ConditionalBound μ (σ i) (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 < s) (hsβ : s < β) (hβ : β ≤ 1)
    (hκ : 0 < κ) (ha : ∀ᵐ y ∂μ.map U, ∀ τ, (S y τ).Active κ)
    (hη : 0 < η) (hg : ∀ᵐ y ∂μ.map U, ∀ τ π, τ ≠ π → (S y τ).Separated (S y π) η)
    (hM : 1 ≤ M)
    (hbound : ∀ᵐ y ∂μ.map U, ∀ᵐ x ∂condDistrib (fun x => x ∘ σ) U μ y, Cutoff (S y) M x)
    (hw : 0 < w) :
    ∀ᵐ y ∂μ.map U, condDistrib (fun x => x ∘ σ) U μ y
      {x | PhysicalTest (system_hermitian (S y)) w w x} ≤
      powerLaw (uniformBase F K M ρ κ η β s ^ n) (spacingExponent β s) w := by
  have h := conditioned_spacing_on S σ hu hfix hn hm hF hi hK hS hμ hρ hs hsβ hβ hκ ha
    hη hg hM hw
  filter_upwards [h,hbound] with y hy hb
  refine (measure_mono_ae ?_).trans hy
  exact hb.mono fun _ hx hh => ⟨hx,hh⟩

/-- Conditional simplicity needs no entry bound, no growth bounds and
no common dimension. -/
theorem conditioned_ae
    (hu : Measurable U) (hfix : ∀ x i t, U (update x (σ i) t) = U x)
    (hμ : ∀ i, ConditionalBound μ (σ i) (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hb : 0 < β) (hβ : β ≤ 1)
    (hκ : 0 < κ) (ha : ∀ᵐ y ∂μ.map U, ∀ τ, (S y τ).Active κ)
    (hη : 0 < η) (hg : ∀ᵐ y ∂μ.map U, ∀ τ π, τ ≠ π → (S y τ).Separated (S y π) η) :
    ∀ᵐ y ∂μ.map U, ∀ᵐ x ∂condDistrib (fun x => x ∘ σ) U μ y,
      ¬ SmallGap (system (S y) x) 0 ∧
        RegularSpectrum (fun z => (system_hermitian (S y) z).eigenvalues) x := by
  have h := conditioned_selection σ hμ hρ hb.le hu hfix
  filter_upwards [h,ha,hg] with y hy hay hgy
  exact physical_ae (S y) hy hρ hb hβ hκ hay hη hgy

end Mbl.Jacobi.Mobile
