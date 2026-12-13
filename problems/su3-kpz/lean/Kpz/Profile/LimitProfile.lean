import Kpz.Profile.WavePhysical
import Kpz.Profile.WaveAngleLag
import Kpz.Profile.WaveEnergyRows
import Kpz.Profile.WaveLagRate
import Kpz.Profile.WaveUnitary
import Kpz.Profile.LimitPhysicalInputs
import Kpz.Profile.WavePhysicalInputs
import Kpz.Profile.WaveInversion
import Kpz.Profile.WaveSchwartz

/-!
# The charge profile from finite products

The charge law of the swap chain admits a joint representation with
all real rows. On this law it suffices to approximate the two phases
by the Green coefficients. The signed distribution of planes,
its coupling with a discrete list and the local approximation at small
momentum are all constructed from these coefficients.
-/
noncomputable section
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace Kpz.Profile

open Kpz.Transport Kpz.ZeroMomentum Kpz.LaxFamily
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
variable {Q : Matrix (Fin d) (Fin d) ℂ}

open Scatter

/-- The Poisson expectation of the cost of a list of classical planes.
The common rejection bound is fixed by the two Green functions. -/
def classicalPhase [NeZero (d-1)] (Q : Matrix (Fin d) (Fin d) ℂ) (C : Cell.Cutoff) :=
  Cell.profile Q C (Cell.uniform_bounds C (NeZero.one_le : 1 ≤ d)).choose_spec.one

/-- The common phase and the charge profile, including the asymptotic
coefficient of the second moment and the spatial decay estimate. -/
def ProfileResult [NeZero (d-1)] (q Q : Matrix (Fin d) (Fin d) ℂ)
    (C : Cell.Cutoff) : Prop :=
    ∃ (Φ : ℝ → ℝ → ℝ) (G : ℝ → ℝ), CommonPhaseLimit (phaseMean q) (classicalPhase Q C) Φ ∧ StrongLimit q G ∧
      11/72 * improvedConstant d ≤ G 0 ∧ 0 < G 0 ∧
      Tendsto (fun t : ℝ => clockMoment q t / t^(4/3:ℝ)) atTop (𝓝 (2*G 0)) ∧
      (∃ L : ℝ, 0 < L ∧ ∀ p y : ℝ, |p-y| ≤ 1 →
        |G p - G y| ≤ L*|p-y| * (1+log |p-y|⁻¹)^11) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ x, |gamma G x| ≤ C*(1+|x|)^(-5/4:ℝ)*log (2+|x|)^11) ∧
      Integrable (gamma G) ∧
      (∀ p, (∫ x, cos (p*x)*gamma G x) = 2*G p) ∧
      (∀ x, gamma G x = 2*(Φ x 1 - Φ x 0) ∧
        Tendsto (fun ε => 2*(classicalPhase Q C ε x 1 - classicalPhase Q C ε x 0)) (𝓝[>] 0) (𝓝 (gamma G x)))

/-- The joint spectral representation and the two first-moment
estimates give a common phase limit and a uniform profile limit,
each with a power rate. -/
theorem profile_of_finite_products [NeZero (d-1)] (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0)
    (htr : trace q = 0) {J : Cut.JointRows hS q Q κ} {C : Cell.Cutoff}
    (h : J.DerivativeEstimate C) :
    ProfileResult q Q C := by
  have hb := (Cell.uniform_bounds C (NeZero.one_le : 1 ≤ d)).choose_spec
  have hp := h.spectralProducts hb hH htr h0
  have hl := h.globalProducts hb hH htr h0
  have ha := (hl.realProducts htr).localProducts.compactApproximation hH h0 htr
  have ht := ha.localApproximation.trigonometric hd hH h0 htr
  obtain ⟨Φ,G,hΦ,hg,he⟩ := profile_of_comparison hd hH h0 htr
    (hp.rectangular.productComparison.phaseComparison hd hH h0 htr) (ht.resolution hd hH h0 htr)
  have hi := ha.gamma_integrable hd hH h0 htr hg
  refine ⟨Φ,G,hΦ,hg,hg.zero_lower hd hH h0 htr,hg.zero_pos hd hH h0 htr,
    hg.clockMoment_tendsto hd hH h0 htr,ha.modulus hd hH h0 htr hg,ha.gamma_decay hd hH h0 htr hg,
    hi,gamma_transform (hg.integrable hd hH h0 htr) (hg.even hd hH h0 htr) hg.continuous hi,
    fun x => ⟨congrArg (2 * ·) (he x).1,(he x).2.const_mul 2⟩⟩

end Kpz.Profile
