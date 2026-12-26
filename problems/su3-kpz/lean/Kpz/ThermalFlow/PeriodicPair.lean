import Kpz.ThermalFlow.PeriodicFlow
import Kpz.ThermalCells.SiteLimit
import Kpz.YangianBoundary.CellMoment

/-!
# Identifying the measured two-point function

The Hamiltonian used for the thermal state and for real-time
evolution is the sum of translates of the supplied density. The
scalar produced by trace centering affects neither operation.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy Kpz.ThermalCurrent Kpz.ThermalTransport
open scoped Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block Periodic RootConstruction

variable {N d m L : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    {A : Obs d (m+1)} {F : ∀ L, Obs d L} {v : Fin N → ℝ}


open Kpz.Singlet
open scoped Fin.CommRing

lemma gibbs_offset {ι : Type} [Fintype ι] [DecidableEq ι]
    (H W : Mat ι) (z : ℂ) (β : ℝ) :
    gibbs (H - z • 1) β W = gibbs H β W := by
  rw [← Kpz.Yangian.Periodic.gibbs_scale,smul_sub,← Complex.coe_smul β (z • (1 : Mat ι)),smul_smul,
    scalar_gibbs,Kpz.Yangian.Periodic.gibbs_scale]

omit [NeZero d] in
lemma sitePair_offset (H : Obs d L) (z : ℂ) (X W : One d) (β t : ℝ) (a b : Fin L) :
    sitePair (H - z • 1) X W β t a b = sitePair H X W β t a b := by
  have he : evo (H - z • 1) t (loc b W) = evo H t (loc b W) := by
    rw [sub_eq_add_neg]
    exact evo_add_of_commute ((Commute.one_left _).smul_left z).neg_left
      ((Commute.one_left _).smul_left z).neg_left t
  simp only [sitePair,he,connected,gibbs_offset]

/-- Physical spin correlation of the periodic Hamiltonian with density A. -/
def periodicPair (A : Obs d (m+1)) (X W : One d) (β t : ℝ) (x : ℤ) (L : ℕ) : ℂ :=
  if hL : L ≠ 0 then
    let _ : NeZero L := ⟨hL⟩
    sitePair (periodicSum L A) X W β t 0 (x:Fin L)
  else 0

variable {Q : RationalSquare V} {c : Flows} {n : ℕ}

theorem periodic_pair (hz : ntr A = 0) (ha : Ends (fun L => F L - interval A L))
    (he : Ends (fun L => F L - combination (Density Q) L c))
    (hw : width c ≤ m+1) (hL : m+1 ≤ L)
    (X W : One d) (β t : ℝ) (x : ℤ) :
    periodicPair A X W β t x L = Q.siteRing c X W β t x L := by
  have hn : L ≠ 0 := by omega
  let _ : NeZero L := ⟨hn⟩
  simp only [periodicPair,RationalSquare.siteRing,dite_eq_left hn,periodic_expansion Q hz ha he hw hL,
    sitePair_offset]

theorem periodic_limit (hz : ntr A = 0) (ha : Ends (fun L => F L - interval A L))
    (he : Ends (fun L => F L - combination (Density Q) L c)) (hw : width c ≤ m+1)
    [NeZero n] (hc : width c + 1 ≤ n) (hv : V.act v ≠ 0) (β t : ℝ) (x : ℤ) :
    Tendsto (fun L : ℕ => (periodicPair A (V.act v) (V.act v) β t x (n*L)).re)
      atTop (𝓝 ((Q.physicalCharge hc v β hv).correlation.C t x)) := by
  refine (Q.spin_limit hc v β hv t x).congr' ?_
  filter_upwards [eventually_ge_atTop (m+1)] with L hL
  rw [periodic_pair hz ha he hw (hL.trans (Nat.le_mul_of_pos_left _ (NeZero.pos n)))]

end Kpz.Yangian.Range
