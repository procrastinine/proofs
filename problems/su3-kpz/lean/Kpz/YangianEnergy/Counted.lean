import Kpz.YangianEnergy.CurrentTerm
import Kpz.YangianEnergy.Lower

/-!
# Current correlations on a ring of cells

A change of basis intertwines both real and imaginary time. Here we
apply it to the current autocorrelation and to the state at two extra
fields, one for the boost successor and one for the physical spin.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy

namespace Periodic

open Kpz.Singlet
open scoped Matrix.Norms.Frobenius

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (e : ι ≃ κ) (H : Mat ι) (t : ℝ)

lemma expI_change : reindex e e (expI H t) = expI (reindex e e H) t := by
  have h := NormedSpace.map_exp (reindexAlgEquiv ℂ ℂ e)
    (reindexAlgEquiv ℂ ℂ e).toLinearMap.continuous_of_finiteDimensional (t • (Complex.I • H))
  rw [← Complex.coe_smul, map_smul, map_smul, coe_reindexAlgEquiv, Complex.coe_smul, Complex.coe_smul] at h
  exact h

lemma evo_change (A : Mat ι) :
    reindex e e (evo H t A) = evo (reindex e e H) t (reindex e e A) := by
  rw [evo, product_change, product_change, expI_change, expI_change]
  rfl

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] in
theorem tilt_reindex (X : Mat ι) (b : ℝ) :
    reindex e e (tilt H t X b) = tilt (reindex e e H) t (reindex e e X) b := by
  ext i j
  rfl

end Periodic

namespace RationalSquare

open Cells Periodic Kpz.Singlet

variable {d m L N : ℕ} [NeZero d] [NeZero m] [NeZero L] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ m) (β : ℝ) (v : Fin N → ℝ)
    (hL : 4 ≤ L)

theorem counted_autocorrelation (t : ℝ) :
    (Q.countedRing hc β v L).autocorrelation β (m*L : ℕ) t =
      let H := Periodic.hamiltonian hL (Q.localTerm (show width c ≤ m by omega)).bond
      let J := Periodic.hamiltonian hL (Q.currentTerm hc v).bond
      (gibbs H β (J * evo H t J)).re / (m*L : ℕ) := by
  rw [Q.countedRing_eq]
  let H := Q.flow (m*L) c
  let J := Q.flowCurrent (m*L) c (V.act v)
  change (gibbs H β (J * evo H t J)).re / _ = _
  rw [← gibbs_change (pack d m L), product_change, evo_change]
  unfold H J
  rw [Q.flow_grouped (show width c ≤ m by omega) hL, Q.current_grouped hc v hL]

theorem counted_drift (s : ℝ) :
    (Q.countedRing hc β v L).drift β (m*L : ℕ) s =
      let H := Periodic.hamiltonian hL (Q.localTerm (show width c ≤ m by omega)).bond
      let W := Periodic.hamiltonian hL (Q.localTerm ((width_shift c).trans hc)).bond
      let Y := Periodic.hamiltonian hL (spinTerm (V.act v) (V.act_herm v) m).bond
      let J := Periodic.hamiltonian hL (Q.currentTerm hc v).bond
      (gibbs (tilt H β W s) 1 (Y * J)).re / (m*L : ℕ) := by
  rw [Q.countedRing_eq]
  let H := Q.flow (m*L) c
  let W := Q.flow (m*L) (shift c)
  let J := Q.flowCurrent (m*L) c (V.act v)
  let Y := charge (d := d) (L := m*L) (V.act v)
  change (gibbs (tilt H β (ThermalState.centered H β W) s) 1 (Y * J)).re / _ = _
  have he : tilt H β (ThermalState.centered H β W) s =
      tilt H β W s - ((s : ℂ) * gibbs H β W) • 1 := by
    rw [tilt, tilt, ThermalState.centered, smul_sub, ← add_sub_assoc,
      ← Complex.coe_smul s (gibbs H β W • _), smul_smul]
  have hy : reindex (pack d m L) (pack d m L) Y =
      Periodic.hamiltonian hL (spinTerm (V.act v) (V.act_herm v) m).bond :=
    (spinTerm (V.act v) (V.act_herm v) m).grouped hL
  rw [he, scalar_gibbs, ← gibbs_change (pack d m L), product_change, hy, tilt_reindex]
  unfold H J W
  rw [Q.flow_grouped (show width c ≤ m by omega) hL, Q.current_grouped hc v hL,
    Q.flow_grouped ((width_shift c).trans hc) hL]

end RationalSquare
end Kpz.Yangian
