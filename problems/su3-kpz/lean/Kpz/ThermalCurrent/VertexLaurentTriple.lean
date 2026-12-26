import Kpz.ThermalCurrent.VertexLaurentList
import Kpz.Yangian.TripleBraid

/-!
# Consistent sorting of the auxiliary list

One real scale works for every triple of distinct levels. The phases
are immaterial because insertions use conjugation by a unitary.
Repeated copies of a given level keep their original order.
-/

noncomputable section

open Matrix Filter Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows

namespace Kpz.ThermalCurrent.Laurent

open Mixed

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}
    [NeZero d] (T : RowFamily V h)

theorem braid_at {r s t : ℕ} (hrs : r < s) (hst : s < t) :
    ∀ᶠ u : ℝ in cofinite, Triple.Agrees (single T u r s) (single T u r t)
      (single T u s t) := by
  have h₁ : (r:ℝ) ≠ s := by exact_mod_cast hrs.ne
  have h₂ : (s:ℝ) ≠ t := by exact_mod_cast hst.ne
  have h₃ : (r:ℝ) ≠ t := by exact_mod_cast (lt_trans hrs hst).ne
  let A := fun j => (T.register j).toRow
  filter_upwards [Triple.braid (A r).monic (A s).monic (A t).monic
    (A r).simple (A s).simple (A t).simple h₁ h₃ h₂] with u hu
  exact hu _ _ _ (T.link_left u r s) (T.link_left u r t) (T.link_left u s t)
    (T.link_cross u r s) (T.link_cross u r t) (T.link_cross u s t)

theorem braid : ∀ᶠ u : ℝ in cocountable, ∀ r s t : ℕ, r < s → s < t →
    ∃ z : ℂ, ‖z‖ = 1 ∧
    let M := firstTwo _ _ (T.Carrier t) (single T u r s)
    let U := left _ (T.Carrier s) _ (single T u r t)
    let L := right (T.Carrier r) _ _ (single T u s t)
    M*U*L = z • (L*U*M) := by
  have hc : (cocountable : Filter ℝ) ≤ cofinite :=
    fun _ he => mem_cocountable.mpr (mem_cofinite.mp he).countable
  let : CountableInterFilter (cocountable : Filter ℝ) :=
    CardinalInterFilter.toCountableInterFilter _ Cardinal.aleph0_lt_aleph_one
  refine eventually_countable_forall.mpr fun r =>
    eventually_countable_forall.mpr fun s =>
    eventually_countable_forall.mpr fun t => ?_
  by_cases h₁ : r < s
  · by_cases h₂ : s < t
    · filter_upwards [(braid_at T h₁ h₂).filter_mono hc] with u hu _ _
      obtain ⟨z,hz,he⟩ := hu
      exact ⟨z,hz,he⟩
    exact Eventually.of_forall fun _ _ h => (h₂ h).elim
  exact Eventually.of_forall fun _ h => (h₁ h).elim

end Kpz.ThermalCurrent.Laurent
