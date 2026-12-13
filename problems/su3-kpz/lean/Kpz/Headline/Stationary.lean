import Kpz.Headline.Profile
import Kpz.Headline.Separation

/-!
# A single choice of probe suffices for the spin chain

The analytic comparison uses one packet for one nonzero traceless
Hermitian charge. Charge independence identifies the thermodynamic
correlations for all other probes, including at finite times. Here
the open-chain scaling law follows from the permutation Hamiltonian.
-/

noncomputable section

open Filter Set Matrix
open scoped Topology

namespace Kpz.Headline

open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Reference

variable {d : ℕ} [NeZero d] {q₀ : Matrix (Fin d) (Fin d) ℂ} {f w : ℝ → ℝ}
  {S : ℕ → Type*} [∀ n, MeasurableSpace (S n)]
  {D : ∀ n, Cut (S n)} {Z : ℝ → ℝ → ℝ} {P : Clock.Packet (S d)}

/-- The cut and reference hypotheses can be checked independently
of the choice of the charge in the conclusion. -/
theorem swap_chain_separation (hd : 10 ^ 250 ≤ d)
    (hF : Shape f) (hf : ∀ y, 0 ≤ f y) (hc : ColourLaw (potential f 1))
    (hW : Shape w) (hw : ∀ y, 0 ≤ w y) (hk : KpzLaw w)
    (he : Effective D Z)
    (hz : ∀ x ∈ Icc (0:ℝ) 1.8, Tendsto (fun u => Z u x) (𝓝[>] 0) (𝓝 (potential f 1 x)))
    (hp : D d = P.toCut)
    (h₀ : q₀ᴴ = q₀) (hn₀ : q₀ ≠ 0) (ht₀ : trace q₀ = 0)
    (htest : P.OneTime (rescaled (Kpz.Setting.ct q₀))) :
    ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 → Distinct q w := by
  intro q hh hn ht
  apply stationary_separation swap_chain_profile hd hh hn ht hF hf hc hW hw hk he hz hp
  intro c hlim
  have hdim : Large d := Threshold.of_nat hd
  have hd' : 2 ≤ d := by exact_mod_cast (show (2:ℝ) ≤ d by linarith only [hdim.ten])
  have htq : Thermodynamic q (Kpz.Setting.ct q₀) := by
    intro t x
    rw [Kpz.Main.charge_independence hd' h₀ hn₀ ht₀ hh hn ht t x]
    simp only [correlation_eq]
    exact Kpz.Experiment.tendsto_trace_swap_chain hh t x
  rwa [hlim.unique htq]

end Kpz.Headline
