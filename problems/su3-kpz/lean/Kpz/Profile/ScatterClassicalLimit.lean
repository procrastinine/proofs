import Kpz.Profile.SharpPhysical
import Kpz.Profile.ScatterPhaseScaling

/-!
# Physical and classical phases for the permutation chain

For any cutoff of the Green coefficients the classical plane cost
converges to a function of the same spatial covariance. A normalized
Hermitian charge in the classical calculation may be chosen independently
of the charge in the quantum chain.
-/

noncomputable section
open Real Matrix MeasureTheory Set Filter
open scoped Topology

namespace Kpz.Profile
open Kpz.Setting Kpz.Rows Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open Kpz.LaxFamily Scatter.Cell Kpz.Experiment Kpz.CurrentBound

variable {d : ℕ} [NeZero d] {q Q : Matrix (Fin d) (Fin d) ℂ} {G : ℝ → ℝ}

theorem exchange_approximations [NeZero (d-1)]
    (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (C : Cutoff) :
    PhaseComparison (phaseMean q) (classicalPhase (Cut.normalizedProbe q) C) ∧
    CompactApproximation q ∧ Resolution (wave q) := by
  obtain ⟨S,hS,hP,_⟩ := permLaxFamilyExists d hd
  obtain ⟨κ,hκ,J,hJ⟩ := Cut.exists_physical hS hP hH h0 ht
  have hr := (J.continuation hH ht).harmonic hJ hP ht
  have h := hr.derivative hd hH ht h0 C
  have hb := (Scatter.Cell.uniform_bounds C (NeZero.one_le : 1 ≤ d)).choose_spec
  have hp := h.spectralProducts hb hH ht h0
  have hl := h.globalProducts hb hH ht h0
  have ha := (hl.realProducts ht).localProducts.compactApproximation hH h0 ht
  have htri := ha.localApproximation.trigonometric hd hH h0 ht
  exact ⟨hp.rectangular.productComparison.phaseComparison hd hH h0 ht,ha,
    htri.resolution hd hH h0 ht⟩

theorem exchange_resolution
    (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) :
    Resolution (wave q) := by
  let : NeZero (d-1) := ⟨by omega⟩
  exact (exchange_approximations hd hH h0 ht smoothCutoff).2.2

theorem StrongLimit.classical_phase [NeZero (d-1)] (hg : StrongLimit q G)
    (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (C : Cutoff) :
    CommonPhaseLimit (phaseMean q) (classicalPhase (Cut.normalizedProbe q) C)
      (fun x t => (|x| + scaledGamma G t x)/2) := by
  obtain ⟨Φ,hΦ⟩ := (exchange_approximations hd hH h0 ht C).1.common_limit
  have he : Φ = (fun x t => (|x| + scaledGamma G t x)/2) :=
    funext fun x => funext fun t => hΦ.formula hg hd hH h0 ht x t
  exact he ▸ hΦ

theorem StrongLimit.classical_phase_normal [NeZero (d-1)] (hg : StrongLimit q G)
    (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    (hQ : Qᴴ = Q) (hQt : trace Q = 0) (hQc : chi Q = 1) (C : Cutoff) :
    CommonPhaseLimit (phaseMean q) (classicalPhase Q C)
      (fun x t => (|x| + scaledGamma G t x)/2) := by
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    simp [chi] at hQc
  have hp : phaseMean q = phaseMean Q := by
    funext N x t
    simp only [phaseMean,chargeCos,Kpz.Main.charge_independence hd hH h0 ht hQ hQ0 hQt]
  rw [hp]
  simpa only [Cut.normalizedProbe,hQc,sqrt_one,Complex.ofReal_one,inv_one,one_smul] using
    (hg.of_charge hd hH h0 ht hQ hQ0 hQt).classical_phase hd hQ hQ0 hQt C

end Kpz.Profile
