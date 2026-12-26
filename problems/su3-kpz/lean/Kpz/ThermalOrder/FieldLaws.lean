import Kpz.ThermalOrder.ArcPowers
import Kpz.ThermalOrder.NoBallistic
import Kpz.ThermalCorrected.PhysicalPowers

/-!
# Spectral and time exponents in a fixed field

The Gibbs exponent contains an independent one-site field. The
Hamiltonian without this field generates time evolution. The spectral
estimates imply the spatial, frequency and transfer laws as well as
the powers of the current response and the mean second moment.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Filter Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Setting Kpz.ThermalState
open Kpz.ThermalTransport Kpz.ThermalCurrent Kpz.ThermalTransport.FiniteRow
open Kpz.Yangian (One)
open scoped Topology


variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {ψ q : One d}

def FieldLaws (η : Bond d) (β : ℝ) (ψ q : One d) : Prop :=
  ∃ (hψ : Admissible η ψ) (hc : η.Conserves q) (ht : trace q = 0) (hn : q ≠ 0),
    let A := polarCharge η β hψ.conserved hψ.herm q hc ht hn
    (∀ t x, Tendsto (polarSpin η β ψ q t x) atTop (𝓝 (A.correlation.C t x))) ∧
    (∀ t, Tendsto (polarTransfer η β ψ q t) atTop (𝓝 (‖A.dynamics.transfer t‖^2))) ∧
    Laws A.spectrum.symm A.correlation ∧
    (∀ u : ℝ, 0 < u → u ≤ 2 →
      Tendsto (fun t => Real.log (polarMoment η β ψ q u t) / Real.log t) atTop (𝓝 (2*u/3))) ∧
    Tendsto (fun t => Real.log (limUnder atTop (polarTransfer η β ψ q t)) / Real.log t)
      atTop (𝓝 (2/3)) ∧
    A.spectrum.symm.I 0 {0} = 0 ∧
    Tendsto (fun T => Real.log (A.spectrum.symm.diffusivity T)/Real.log T) atTop (𝓝 (1/3)) ∧
    Tendsto (fun T => Real.log (T⁻¹ * ∫ t in (0:ℝ)..T, polarMoment η β ψ q 2 t)/Real.log T)
      atTop (𝓝 (4/3))

theorem FieldLaws.of_arcs (hψ : Admissible η ψ) (hc : η.Conserves q) (ht : trace q = 0)
    (hn : q ≠ 0) (hq : qᴴ = q)
    (hz : ∀ n, gibbs (fieldEnergy η β ψ (edges n)) 1 (loc (middle n).castSucc q) = 0)
    (ha : Arcs (polarCharge η β hψ.conserved hψ.herm q hc ht hn).spectrum.symm.currentMass) :
    FieldLaws η β ψ q := by
  let G := GibbsLimit.polar η β hψ.conserved hψ.herm
  have hχ := G.susceptibility_positive q ht hn
  let A := polarCharge η β hψ.conserved hψ.herm q hc ht hn
  have h₁ := G.polarSpin_limit q hc hχ hq hz
  have h₂ := G.polarTransfer_limit q hc hχ (open_current hc)
  have h₃ := laws A.transform ha
  obtain ⟨h₄,h₅,h₆⟩ := ha.time_powers A.transform A.symm_continuous
  refine ⟨hψ,hc,ht,hn,h₁,h₂,h₃,fun u hu hu' => ?_,?_,h₄,h₅,?_⟩
  · simp only [polarMoment_eq hψ hc ht hn h₁]
    exact h₃.spatial u hu hu'
  · exact (h₃.transfer A.dynamics).congr fun t => by rw [(h₂ t).limUnder_eq]; rfl
  · simp_rw [polarMoment_eq hψ hc ht hn h₁]
    exact h₆

end Kpz.ThermalOrder
