module

public import Mbl.Jacobi.MobileConditioning
public import Mbl.Jacobi.PhysicalTransfer

/-!
# Random interactions in the original probability space

Integrating the conditional bound only needs joint measurability of the
matrix. In particular the interactions may have arbitrary correlations
with the fields. When the whole model is affine in the ambient variables,
the estimate also controls the tests using every ambient derivative.
-/

@[expose] public section
noncomputable section

open Function Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Mbl.Jacobi

open Probability

theorem physical_zero_iff {D J : Type*} [DecidableEq D] [Fintype J] [DecidableEq J]
    {H : (D → ℝ) → Matrix J J ℂ} {hH : ∀ x, (H x).IsHermitian} {x : D → ℝ} :
    ¬ PhysicalTest hH 0 0 x ↔
      ¬ SmallGap (H x) 0 ∧ RegularSpectrum (fun y => (hH y).eigenvalues) x := by
  constructor
  · intro h
    exact ⟨fun he => h (Or.inl he),regularSpectrum_of_good (fun he => h (Or.inr he))⟩
  · rintro ⟨hg,hs,hr,hf⟩ (he|he|⟨a,b,hab,he|he⟩)
    · exact hg he
    · exact he hr
    · exact hab (hs (sub_eq_zero.mp (abs_nonpos_iff.mp he)))
    · obtain ⟨i,hi⟩ := hf a b hab
      exact hi (abs_nonpos_iff.mp (he i))

namespace Mobile

variable {I Ω J D Y : Type*} [Fintype I] [DecidableEq I] [Fintype Ω] [DecidableEq Ω]
    [Fintype J] [DecidableEq J] [DecidableEq D] [MeasurableSpace Y]
    {F K κ η ρ β M s w r : ℝ} {n : ℕ}

/-- The physical Hamiltonian can have a different basis, provided
its entire list of energies is realized by the indicated sectors. -/
def Realizes (A : SpectralBlock I J) (S : Ω → Mobile I) : Prop :=
  ∃ e : J ≃ Basis S, ∀ x,
    HasLevels (A.H x) (fun a => (S (e a).1).energy x (e a).2)

lemma Realizes.transfer {A : SpectralBlock I J} {S : Ω → Mobile I}
    (h : Realizes A S) (hw : 0 ≤ w) {x : I → ℝ} (ht : PhysicalTest A.hermitian w r x) :
    PhysicalTest (system_hermitian S) w r x := by
  obtain ⟨e,he⟩ := h
  exact physical_transfer (Sectors.direct (fun τ => (S τ).block)) e he hw ht

theorem realizes_direct (S : Ω → Mobile I) :
    Realizes (Sectors.direct (fun τ => (S τ).block)) S :=
  ⟨Equiv.refl _,system_levels S⟩

variable (S : Y → Ω → Mobile I) (A : Y → SpectralBlock I J)
    {μ : Measure (D → ℝ)} [IsProbabilityMeasure μ]
    {U : (D → ℝ) → Y} (σ : I ↪ D)

/-- Integrate the conditional inequality in a measurable family of
matrices. The choice of diagonalization may be arbitrary. -/
theorem random_spacing
    (hu : Measurable U) (hfix : ∀ x i t, U (update x (σ i) t) = U x)
    (hmodel : ∀ᵐ y ∂μ.map U, Realizes (A y) (S y))
    (hH : Measurable (fun p : Y × (I → ℝ) => (A p.1).H p.2))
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
    μ {x | PhysicalTest (A (U x)).hermitian w w (x ∘ σ)} ≤
      powerLaw (uniformBase F K M ρ κ η β s ^ n) (spacingExponent β s) w := by
  have hf : Measurable (fun x : D → ℝ => x ∘ σ) :=
    Measurable.of_eval fun i => measurable_pi_apply (σ i)
  refine measure_of_conditioned (P := fun y x => PhysicalTest (A y).hermitian w w x)
    hu hf (measurableSet_physical A hH hw.le w) ?_
  have h := conditioned_spacing S σ hu hfix hn hm hF hi hK hS hμ hρ hs hsβ hβ
    hκ ha hη hg hM hbound hw
  filter_upwards [h,hmodel] with y hy hmodel'
  exact (measure_mono fun _ ht => hmodel'.transfer hw.le ht).trans hy

/-- In an affine ambient model freezing the auxiliary coordinates gives
a sufficient test, since retaining more field derivatives can only
improve distinguishability. -/
theorem ambient_spacing (G : SpectralBlock D J)
    (hu : Measurable U) (hfix : ∀ x i t, U (update x (σ i) t) = U x)
    (he : ∀ x, G.H x = (A (U x)).H (x ∘ σ))
    (hmodel : ∀ᵐ y ∂μ.map U, Realizes (A y) (S y))
    (hH : Measurable (fun p : Y × (I → ℝ) => (A p.1).H p.2))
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
    μ {x | PhysicalTest G.hermitian w w x} ≤
      powerLaw (uniformBase F K M ρ κ η β s ^ n) (spacingExponent β s) w :=
  (measure_mono fun _ ht => physical_freeze G U σ A hfix he hw.le ht).trans
    (random_spacing S A σ hu hfix hmodel hH hn hm hF hi hK hS hμ hρ hs hsβ hβ
      hκ ha hη hg hM hbound hw)

/-- No support or cardinality bounds are required for almost sure
simplicity of a measurable family with random couplings. -/
theorem random_ae
    (hu : Measurable U) (hfix : ∀ x i t, U (update x (σ i) t) = U x)
    (hmodel : ∀ᵐ y ∂μ.map U, Realizes (A y) (S y))
    (hH : Measurable (fun p : Y × (I → ℝ) => (A p.1).H p.2))
    (hμ : ∀ i, ConditionalBound μ (σ i) (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hb : 0 < β) (hβ : β ≤ 1)
    (hκ : 0 < κ) (ha : ∀ᵐ y ∂μ.map U, ∀ τ, (S y τ).Active κ)
    (hη : 0 < η) (hg : ∀ᵐ y ∂μ.map U, ∀ τ π, τ ≠ π → (S y τ).Separated (S y π) η) :
    ∀ᵐ x ∂μ, ¬ SmallGap ((A (U x)).H (x ∘ σ)) 0 ∧
      RegularSpectrum (fun z => ((A (U x)).hermitian z).eigenvalues) (x ∘ σ) := by
  have hf : Measurable (fun x : D → ℝ => x ∘ σ) :=
    Measurable.of_eval fun i => measurable_pi_apply (σ i)
  have hn := conditioned_ae S σ hu hfix hμ hρ hb hβ hκ ha hη hg
  have hz : μ {x | PhysicalTest (A (U x)).hermitian 0 0 (x ∘ σ)} ≤ 0 := by
    refine measure_of_conditioned (P := fun y x => PhysicalTest (A y).hermitian 0 0 x)
      hu hf (measurableSet_physical A hH le_rfl 0) ?_
    filter_upwards [hn,hmodel] with y hy hm
    have hh : ∀ᵐ x ∂condDistrib (fun x => x ∘ σ) U μ y,
        ¬PhysicalTest (A y).hermitian 0 0 x := hy.mono fun _ h => fun he =>
      (physical_zero_iff.mpr h) (hm.transfer le_rfl he)
    exact le_of_eq (by simpa using ae_iff.mp hh)
  have hh : ∀ᵐ x ∂μ, ¬PhysicalTest (A (U x)).hermitian 0 0 (x ∘ σ) :=
    ae_iff.mpr (by simpa using le_zero_iff.mp hz)
  exact hh.mono fun _ h => physical_zero_iff.mp h

end Mobile

end Mbl.Jacobi
