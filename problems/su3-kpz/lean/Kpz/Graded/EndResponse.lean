import Kpz.Graded.OrderedPair
import Kpz.ThermalOrder.EndPositive

/-!
# Susceptibility of a graded chain in a conserved field

The ordered pairs give a commutator of twice the spin difference across
each bond. This applies to mutually commuting Hermitian matrices that
preserve parity, including arbitrary real diagonal fields and charges.
-/

noncomputable section

open Matrix Finset Filter MeasureTheory Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Singlet
open Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalOrder Kpz.Rows Kpz.CurrentBound
open Kpz.Yangian (One Two)
open scoped Matrix.Norms.L2Operator Topology

namespace Kpz.Graded

variable {d n : ℕ} [NeZero d] {odd : Fin d → Prop} [DecidablePred odd] {ψ p q : One d}

open Kpz.ThermalOrder.Boundary

lemma block_field (hψ : Block odd ψ) (he : ψᴴ = ψ) : Admissible (bond odd) ψ :=
  ⟨he,bond_conserves hψ⟩

theorem end_telescope (hψ : Block odd ψ) (hq : Block odd q) (hc : Commute q ψ) :
    Telescopes (bond odd) ψ q 2 := fun n =>
  ⟨Pairs.ordered odd q n,Pairs.ordered_bond hq,Pairs.ordered_total hψ hc n⟩

theorem graded_end (hψ : Block odd ψ) (hp : Block odd p) (hq : Block odd q)
    (eψ : ψᴴ = ψ) (ep : pᴴ = p) (eq : qᴴ = q)
    (hψp : Commute p ψ) (hψq : Commute q ψ) (hpq : Commute q p) (β : ℝ) :
    endMean (bond odd) β ψ q = ∫ v in (0:ℝ)..1, bulkMean (bond odd) (v*β) ψ q ∧
    HasDerivAt (fun t => (endMean (bond odd) β (vary ψ p t) q).re)
      (∫ v in (0:ℝ)..1, chi (block_field hψ eψ) (v*β) q p) 0 := by
  refine end_response (block_field hψ eψ) (block_field hp ep) hψp eq hψq hpq
    (show (2:ℝ) ≠ 0 by norm_num) (fun t => end_telescope ?_ hq (vary_commute hψq hpq t)) β
  intro i j h
  by_cases hij : ψ i j = 0
  · apply hp i j
    intro he
    simp [vary,hij,he] at h
  exact hψ i j hij

omit [NeZero d] [DecidablePred odd] in
lemma diagonal_block (odd : Fin d → Prop) (a : Fin d → ℂ) : Block odd (diagonal a) := by
  intro i j h
  by_cases e : i = j
  · rw [e]
  · exact (h (diagonal_apply_ne _ e)).elim

theorem graded_slope (hψ : Block odd ψ) (hq : Block odd q)
    (eψ : ψᴴ = ψ) (eq : qᴴ = q) (hc : Commute q ψ) (hne : ∀ a : ℂ, q ≠ a • 1) (β : ℝ) :
    0 < deriv (fun t => (endMean (bond odd) β (vary ψ q t) q).re) 0 := by
  rw [(graded_end hψ hq hq eψ eq eq hc hc (.refl _) β).2.deriv]
  exact integrated_positive (block_field hψ eψ) (block_field hq eq) hc hne β

end Kpz.Graded
