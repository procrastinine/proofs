import Kpz.YangianEnergy.TiltedVariance
import Kpz.ThermalCells.Grouped

/-!
# The small-field hypothesis for all finite combinations

One constant works for all cell counts, inverse temperatures in a
fixed compact interval and fields of magnitude at most one. In
particular it controls the fluctuation-scale window required for
the finite-volume lower bound.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast
open scoped Matrix.Norms.Operator ContDiff

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy Periodic

lemma Periodic.fit {m L : ℕ} [NeZero L] {c : Flows} (hc : width c + 1 ≤ m) :
    width c + 1 ≤ m*L := hc.trans (Nat.le_mul_of_pos_right m (NeZero.pos L))

namespace RationalSquare

variable {d m N : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows}

theorem fluctuation_bound (hc : width c + 1 ≤ m) (v : Fin N → ℝ) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ} [NeZero L], 4 ≤ L → ∀ {β : ℝ}, |β| ≤ T →
      let P := Q.flowRing (fit (L := L) hc) β v
      ∀ Z ∈ ({P.Q, P.X} : Set (Matrix P.ι P.ι ℂ)), ∀ {s : ℝ}, |s| ≤ 1 →
        |(connected (tilt P.H β Z s) 1 Z Z).re| ≤ C * (m*L : ℕ) := by
  obtain ⟨h, W, Y, hh, hw, hy, he⟩ := Q.grouped hc (V.act_herm v)
  obtain ⟨A, ha, hX⟩ := tilt_bound_of_basis hh hw T
  obtain ⟨B, hb, hQ⟩ := tilt_bound_of_basis hh hy T
  refine ⟨max A B, le_max_of_le_left ha, ?_⟩
  intro L _ hL β hβ P Z hz s hs
  obtain ⟨e, eH, eW, eY⟩ := he L hL
  have hl : (L : ℝ) ≤ (m*L : ℕ) := by
    exact_mod_cast Nat.le_mul_of_pos_left L (NeZero.pos m)
  rcases hz with rfl|hz
  · exact (hQ hL e eH eY hβ hs).trans (mul_le_mul (le_max_right _ _) hl (by positivity)
      (le_max_of_le_right hb))
  rw [Set.mem_singleton_iff.mp hz]
  change |(connected (tilt (Q.flow (m*L) c) β (ThermalState.centered _ _ (Q.flow _ (shift c))) s)
    1 (ThermalState.centered _ _ (Q.flow _ (shift c))) (ThermalState.centered _ _ (Q.flow _ (shift c)))).re| ≤ _
  erw [tilt_center (Q.flow (m*L) c) (Q.flow (m*L) (shift c)) β (Q.flow_herm c) (Q.flow_herm (shift c)) s]
  exact (hX hL e eH eW hβ hs).trans (mul_le_mul (le_max_left _ _) hl (by positivity)
    (le_max_of_le_left ha))

theorem smallFields (hc : width c + 1 ≤ m) (v : Fin N → ℝ) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ} [NeZero L], 4 ≤ L → ∀ {β : ℝ}, |β| ≤ T →
      (Q.flowRing (fit (L := L) hc) β v).SmallFields β (m*L : ℕ) C := by
  obtain ⟨C, hc', he⟩ := Q.fluctuation_bound hc v T
  refine ⟨C, hc', ?_⟩
  intro L _ hL β hβ
  obtain ⟨hq, hx, _⟩ := Q.flow_means (fit (L := L) hc) β v
  apply (ThermalHierarchy.Ring.smallFields_of_zero _ hq hx _ _).mpr
  intro W hw s hs
  have hl : 1 ≤ ((m*L : ℕ) : ℝ) := by exact_mod_cast NeZero.pos (m*L)
  exact he hL hβ W hw ((abs_le.mpr hs).trans
    (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hl)))

end RationalSquare

end Kpz.Yangian
