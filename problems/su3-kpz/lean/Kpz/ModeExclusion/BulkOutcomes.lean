import Kpz.ModeExclusion.BulkLaw
import Kpz.ModeExclusion.BlockMeasurement

/-!
# The unique joint law and its exact moments

Each fixed pair of blocks has a well-defined law of two measurements
in the infinite chain. Its centered difference has the fourth cumulant
used in the comparison with stationary growth modes.
-/
noncomputable section
open Matrix Finset MeasureTheory Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
open Kpz.Yangian Kpz.Yangian.Periodic Kpz.LaxFamily Kpz.Experiment Kpz.ModeExclusion.Microscopic.Interval


theorem bulkOutcomes_unique (hh : qᴴ = q) {b : ℕ → ℤ} {L : ℕ → ℕ}
    (hframe : ∀ M : ℕ, ∀ᶠ z in atTop, b z ≤ -(M:ℤ) ∧ (M:ℤ)+1 ≤ b z+L z)
    (N t i j : ℕ) {P : ProbabilityMeasure (ℝ × ℝ)}
    (hp : Tendsto (fun z => spinProbability hh N t i j (b z) (L z)) atTop (𝓝 P)) :
    P = bulkProbability hh N t i j :=
  tendsto_nhds_unique hp (spinOutcomes_tendsto hh hframe N t i j)

theorem bulkOutcomes_joint (hh : qᴴ = q) (N t i j k l : ℕ) :
    joint (bulkOutcomes hh N t i j) Prod.snd Prod.fst k l = blockProduct q N t i j k l :=
  tendsto_nhds_unique
    (spinOutcomes_integral hh (b:=fun z => -(z:ℤ)) (L:=fun z => 2*z+1)
      center_frame N t i j (fun x => x.2^k * x.1^l))
    (spinOutcomes_joint hh (b:=fun z => -(z:ℤ)) (L:=fun z => 2*z+1)
      center_frame N t i j k l)

theorem bulkOutcomes_marginals (hh : qᴴ = q) (N t i j k : ℕ) :
    raw (bulkOutcomes hh N t i j) Prod.fst k = (blockMoment q N k).re ∧
    raw (bulkOutcomes hh N t i j) Prod.snd k = (blockMoment q N k).re := by
  have he := spinOutcomes_marginals hh (b:=fun z => -(z:ℤ)) (L:=fun z => 2*z+1)
      center_frame N t i j
  have h := spinOutcomes_integral hh (b:=fun z => -(z:ℤ)) (L:=fun z => 2*z+1)
      center_frame N t i j
  constructor
  · exact tendsto_nhds_unique (h (fun x => x.1 ^ k))
      (tendsto_const_nhds.congr' (he.mono fun _ hz => (hz k).1.symm))
  · exact tendsto_nhds_unique (h (fun x => x.2 ^ k))
      (tendsto_const_nhds.congr' (he.mono fun _ hz => (hz k).2.symm))

theorem bulkOutcomes_centered (hh : qᴴ = q) (N t i j : ℕ) :
    (∫ x, (x.2-x.1) ∂bulkOutcomes hh N t i j) = 0 := by
  rw [integral_sub (bulkOutcomes_integrable _ _ _ _ _ Prod.snd)
    (bulkOutcomes_integrable _ _ _ _ _ Prod.fst),sub_eq_zero]
  obtain ⟨hl,hr⟩ := bulkOutcomes_marginals hh N t i j 1
  simpa only [raw,pow_one] using hr.trans hl.symm

theorem bulkOutcomes_cumulant (hh : qᴴ = q) (N t i j : ℕ) :
    cumulant (bulkOutcomes hh N t i j) (fun x => x.2-x.1) = blockCumulant q N t i j := by
  have h (k : ℕ) := spinOutcomes_integral hh (b:=fun z => -(z:ℤ)) (L:=fun z => 2*z+1)
      center_frame N t i j (fun x => (x.2-x.1)^k)
  exact tendsto_nhds_unique ((h 4).sub ((h 2).pow 2 |>.const_mul 3))
    (spinOutcomes_cumulant hh (b:=fun z => -(z:ℤ)) (L:=fun z => 2*z+1)
      center_frame N t i j)

end Kpz.ModeExclusion.Microscopic
