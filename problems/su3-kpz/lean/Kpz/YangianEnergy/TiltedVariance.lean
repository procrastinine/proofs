import Kpz.YangianEnergy.ChangeBasis

/-!
# Tilted variances with arbitrary inverse temperature

The two-site interaction may vary with both the inverse temperature
and the tilt. A common norm bound gives a common variance estimate,
which survives a change of basis and centering of the perturbation.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Yangian Kpz.ThermalState
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.Yangian.Periodic

open Kpz.ThermalHierarchy

variable {d L : ℕ} [NeZero d] [NeZero L] {h W : Two d}

omit [NeZero d] in
lemma tilt_hamiltonian (hL : 4 ≤ L) (h W : Two d) (β s : ℝ) :
    tilt (hamiltonian hL h) β (hamiltonian hL W) s =
      hamiltonian hL (tilt h β W s) := by
  unfold tilt hamiltonian link
  simp only [map_add, ← Complex.coe_smul, map_smul, Finset.sum_add_distrib, Finset.smul_sum]

omit [NeZero d] in
lemma tilt_norm (h W : Two d) {β s T : ℝ} (hb : |β| ≤ T) (hs : |s| ≤ 1) :
    ‖tilt h β W s‖ ≤ |T| * ‖h‖ + ‖W‖ := by
  have he := norm_add_le (β • h) (s • W)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at he
  exact he.trans (add_le_add (mul_le_mul_of_nonneg_right (hb.trans (le_abs_self _)) (norm_nonneg _))
    (mul_le_of_le_one_left (norm_nonneg _) hs))

theorem tilt_bound (hh : hᴴ = h) (hw : Wᴴ = W) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ} [NeZero L] (hL : 4 ≤ L) {β s : ℝ},
      |β| ≤ T → |s| ≤ 1 →
      |(connected (tilt (hamiltonian hL h) β (hamiltonian hL W) s) 1
        (hamiltonian hL W) (hamiltonian hL W)).re| ≤ C * L := by
  obtain ⟨C, hc, he⟩ := ring_variance (|T| * ‖h‖ + ‖W‖) 1 (by positivity) hw
  refine ⟨C, hc, ?_⟩
  intro L _ hL β s hb hs
  rw [tilt_hamiltonian]
  exact he hL (tilt_herm hh hw β s) (tilt_norm h W hb hs)

theorem tilt_bound_of_basis (hh : hᴴ = h) (hw : Wᴴ = W) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ} [NeZero L] (hL : 4 ≤ L)
      {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ≃ Cfg d L) {H X : Mat ι},
      reindex e e H = hamiltonian hL h → reindex e e X = hamiltonian hL W →
      ∀ {β s : ℝ}, |β| ≤ T → |s| ≤ 1 →
        |(connected (tilt H β X s) 1 X X).re| ≤ C * L := by
  obtain ⟨C, hc, he⟩ := tilt_bound hh hw T
  refine ⟨C, hc, ?_⟩
  intro L _ hL ι _ _ e H X hH hX β s hb hs
  rw [← tilt_change e, hH, hX]
  exact he hL hb hs

end Kpz.Yangian.Periodic
