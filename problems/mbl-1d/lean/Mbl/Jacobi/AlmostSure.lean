module

public import Mbl.Jacobi.Spin
public import Mbl.Probability.Null

/-!
# Simplicity and nonzero field derivatives

Any power law with positive exponent rules out coincidences and flat
pairs simultaneously. For the exchange chain these consequences hold
on the full spin space, across all particle numbers.
-/

@[expose] public section
noncomputable section

open Function Matrix MeasureTheory

namespace Mbl.Jacobi

open Probability

variable {I K : Type*} [DecidableEq I]
    {e : (I → ℝ) → K → ℝ} {x : I → ℝ} {w w' r r' : ℝ}

lemma PairTest.mono (h : PairTest e w r x) (hw : w ≤ w') (hr : r ≤ r') :
    PairTest e w' r' x := by
  refine h.imp_right ?_
  rintro ⟨a,b,hab,hh⟩
  exact ⟨a,b,hab,hh.imp (fun he => he.trans hw) (fun hf i => (hf i).trans hr)⟩

/-- A simple spectrum with all coordinate derivatives defined and every
pair of levels distinguished by at least one derivative. -/
def RegularSpectrum (e : (I → ℝ) → K → ℝ) (x : I → ℝ) : Prop :=
  Injective (e x) ∧ RegularLevels e x ∧ ∀ a b, a ≠ b →
    ∃ i, fieldDerivative (fun y => e y a - e y b) i x ≠ 0

lemma regularSpectrum_of_good (h : ¬ PairTest e 0 0 x) : RegularSpectrum e x := by
  refine ⟨injective_of_good h le_rfl, regularLevels_of_good h, ?_⟩
  intro a b hab
  by_contra! he
  exact h (Or.inr ⟨a,b,hab,Or.inr (fun i => by rw [he i, abs_zero])⟩)

variable [Fintype K] [DecidableEq K] {H : (I → ℝ) → Matrix K K ℂ}
    {hH : ∀ y, (H y).IsHermitian}

lemma PhysicalTest.mono (h : PhysicalTest hH w r x) (hw : w ≤ w') (hr : r ≤ r') :
    PhysicalTest hH w' r' x := by
  refine h.imp ?_ (fun hh => hh.mono hw hr)
  rintro ⟨p,z,hg,ho⟩
  exact ⟨p,z,hg.trans hw,ho⟩

theorem ae_regularSpectrum {μ : Measure (I → ℝ)} {C s : ℝ} (hs : 0 < s)
    (h : ∀ w : ℝ, 0 < w → μ {x | PhysicalTest hH w w x} ≤ powerLaw C s w) :
    ∀ᵐ x ∂μ, ¬ SmallGap (H x) 0 ∧ RegularSpectrum (fun y => (hH y).eigenvalues) x := by
  have ht : μ {x | PhysicalTest hH 0 0 x} = 0 :=
    null_of_powerLaw hs fun w hw =>
      (measure_mono fun _ hh => PhysicalTest.mono hh hw.le hw.le).trans (h w hw)
  have he : ∀ᵐ x ∂μ, ¬ PhysicalTest hH 0 0 x := ae_iff.mpr (by simpa using ht)
  exact he.mono fun _ hx => ⟨fun hg => hx (Or.inl hg),
    regularSpectrum_of_good (fun hd => hx (Or.inr hd))⟩

variable {n : ℕ} {M ρ β : ℝ} {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ]

/-- Simplicity and first-order separation of the physical spin spectrum. -/
theorem spin_ae (A : Chain n)
    (hμ : ∀ i, ConditionalBound μ i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hb : 0 < β) (hβ : β ≤ 1) (hM : 1 ≤ M)
    (hbound : ∀ᵐ x ∂μ, Bounded (A.sample x) M) :
    ∀ᵐ x ∂μ, ¬ SmallGap (A.spin x) 0 ∧
      RegularSpectrum (fun y => (A.spin_hermitian y).eigenvalues) x :=
  ae_regularSpectrum (spacingExponent_pos (half_pos hb) (half_lt_self hb))
    fun _ hw => spin_physical_spacing A hμ hρ (half_pos hb) (half_lt_self hb) hβ hM hbound hw

end Mbl.Jacobi
