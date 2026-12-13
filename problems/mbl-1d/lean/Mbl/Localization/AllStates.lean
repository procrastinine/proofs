module

public import Mbl.Localization.SpinState
public import Mbl.Localization.SpinConsistency

/-!
# Polarization simultaneously in every finite-volume eigenstate

A single null set suffices for full many-body simplicity on every
finite subset of the integer line. Intersecting its complement with
the event for volume-consistent conserved spins gives control of
actual eigenvectors in every interval containing the chosen site.
There is no further loss in the exceptional probability.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Finset Matrix MeasureTheory Mbl.Memory Mbl.Probability
open scoped ENNReal

namespace Extension

variable {A : Matrix ℤ ℤ ℝ} {i : ℤ} {M ρ β s ε g q r : ℝ} {x : ℤ → ℝ}
    {μ : Measure (ℤ → ℝ)} [IsProbabilityMeasure μ]

/-- Absence of every finite-volume coincidence, together with
a distinguishing occupation for every pair of eigenstates. -/
def AllMarked (A : Matrix ℤ ℤ ℝ) (x : ℤ → ℝ) : Prop :=
  ∀ S : Finset ℤ, Spin.Marked (Spin.exchange (sampled A S x))

/-- Simplicity holds simultaneously on all finite sets, with no
smallness or boundedness assumption on the sampling range. -/
theorem all_marked (ha : Background A g) {p : ℝ → ℝ≥0∞}
    (hμ : ∀ j, ConditionalBound μ j p) (hp : p 0 = 0) :
    ∀ᵐ x ∂μ, AllMarked A x := by
  refine ae_all_iff.mpr fun S => ?_
  have hh := Spin.exchange_hermitian (sites S).injective (ha.path_slice S)
    (spectral (slice_hermitian ha.hermitian S))
  have hm := Spin.interacting_marked (σ := sites S) (fun _ => hh)
    (fun _ _ => measurable_const) (fun _ _ _ => rfl) (fun j => hμ (sites S j)) hp
  filter_upwards [hm] with y hy
  have he : Spin.exchange (sampled A S y) =
      Spin.exchange (slice A S) + realDiag (Spin.energy (y ∘ sites S)) := by
    rw [sampled, ← Mbl.Jacobi.exchange_diagonal]
    simp only [Spin.exchange, Matrix.add_apply, add_smul, sum_add_distrib]
  rwa [he]

theorem AllMarked.labeled (h : AllMarked A x) (ha : Background A g)
    (S : Finset ℤ) (U : Modes (sampled A S x)) (v : State (Spin.exchange (sampled A S x))) :
    ∃! c, Spin.Labeled (sites S).injective U v c :=
  (h S).labeled (Spin.diagonalizer_spec (sites S).injective
    (Spin.path_diagonal (ha.path_slice S) _) U) v

/-- A common event for sign localization, volume consistency and
polarization of every eigenstate with its own unique label. -/
structure AllStates (ha : A.IsHermitian) (x : ℤ → ℝ) (i : ℤ) (q r : ℝ) : Prop where
  consistent : Consistent ha x i q r
  marked : AllMarked A x
  readout : ∀ (a b : ℤ) (u : Finset.Icc a b), (u : ℤ) = i →
    ∀ (U : Modes (sampled A (Finset.Icc a b) x))
      (v : State (Spin.exchange (sampled A (Finset.Icc a b) x))),
    ∃! c, Spin.Labeled (sites (Finset.Icc a b)).injective U v c ∧ Spin.Readout v.vec c u q

theorem Consistent.all_states (ha : Background A g)
    (hc : Consistent ha.hermitian x i q r) (hm : AllMarked A x) :
    AllStates ha.hermitian x i q r := by
  refine ⟨hc, hm, fun a b u hu U v => ?_⟩
  obtain ⟨c, he, hs⟩ := hm.labeled ha _ U v
  exact ⟨c, ⟨he, he.readout _ _ (hc.spin a b u hu U)⟩, fun d hd => hs d hd.1⟩

/-- All normalized states in every interval have a unique spin
string. At the tested site the wrong-bit probability is at most
4q²/(1−q)² for q = g^(1−ε), with the same uniform sign and volume
estimates. Neither the energies nor the states have to be selected
as measurable functions of the fields. -/
theorem all_volume_eigenstates (ha : Background A g)
    (hμ : ∀ j, ConditionalBound μ j (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 < s) (hsβ : s < β) (hβ : β ≤ 1)
    (hM : 0 ≤ M) (hg : 0 < g) (hε : 0 < ε) (hw : Weak M ρ β s ε g)
    (hb : g ^ (ε * s * β / 32) < 1) (hq : g ^ (1 - ε) ≤ 1 / 17)
    (hm : ∀ᵐ y ∂μ, ∀ j, |A j j + y j| ≤ M) (i : ℤ) :
    let b := g ^ (ε * s * β / 32)
    μ {x | ¬ AllStates ha.hermitian x i (g ^ (1 - ε)) (g ^ (1 - 2 * ε))} ≤
      ENNReal.ofReal (2 * b / (1 - b)) := by
  have hz : powerLaw ρ β 0 = 0 := by
    simp [powerLaw, Real.zero_rpow (hs.trans hsβ).ne']
  refine (measure_mono_ae ?_).trans (volume_consistency ha hμ hρ hs hsβ hβ hM hg hε
    hw hb hq hm i)
  exact (all_marked ha hμ hz).mono fun _ hy hn hc => hn (Consistent.all_states ha hc hy)

end Extension

end Mbl.Localization
