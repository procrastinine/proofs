import Kpz.YangianEnergy.FieldLimit
import Kpz.YangianEnergy.Counted

/-!
# A differentiable thermodynamic drift for every hierarchy

The current drift and its derivative in the successor direction have
a common thermodynamic limit on an interval around each Gibbs state.
The derivative here is the derivative of the limiting drift itself.
-/

noncomputable section

open Matrix Filter Topology Kpz.LaxFamily Kpz.ThermalHierarchy Kpz.ThermalTransport
open Kpz.ThermalState Kpz.Lax Kpz.CurrentBound

namespace Kpz.Yangian.RationalSquare

open Cells Periodic

variable {d m N : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ m) (β : ℝ) (v : Fin N → ℝ)

/-- Geometric convergence holds on a common open interval in the
coefficient of the successor charge. -/
theorem drift_geometric :
    let g := fun n => (Q.countedRing hc β v n).drift β (m*n : ℕ)
    Geometric (Set.Ioo (-(1/2)) (1/2)) g ∧
    Geometric (Set.Ioo (-(1/2)) (1/2)) (fun n => deriv (g n)) ∧
    (∀ᶠ n : ℕ in atTop, Differentiable ℝ (g n)) := by
  let h := Q.localTerm (show width c ≤ m by omega)
  let W := Q.localTerm ((width_shift c).trans hc)
  let Y := spinTerm (V.act v) (V.act_herm v) m
  let J := Q.currentTerm hc v
  have hY {n : ℕ} [NeZero n] (hn : 4 ≤ n) :
      reindex (pack d m n) (pack d m n) (charge (V.act v)) = hamiltonian hn Y.bond :=
    Y.grouped hn
  have hH {n : ℕ} [NeZero n] (hn : 4 ≤ n) :
      reindex (pack d m n) (pack d m n) (Q.flow (m*n) c) = hamiltonian hn h.bond :=
    Q.flow_grouped (by omega) hn
  have hW {n : ℕ} [NeZero n] (hn : 4 ≤ n) :
      reindex (pack d m n) (pack d m n) (Q.flow (m*n) (shift c)) = hamiltonian hn W.bond :=
    Q.flow_grouped ((width_shift c).trans hc) hn
  refine field_limit (m := m) (β := β) (J := J.bond) h.bond_herm W.bond_herm Y.bond_herm
    ?_ ?_ ?_ ?_
  · intro n _ hn
    exact funext (Q.counted_drift hc β v hn)
  · intro n _ hn
    have hf := fit (L := n) hc
    rw [← hH hn, ← hW hn]
    exact (Q.flow_commute (L := m*n) (c := c) (by omega) ((width_shift c).trans hf)).map
      (cellMap d m n)
  · intro n _ hn s
    rw [← hH hn, ← hW hn, ← hY hn, ← tilt_reindex]
    exact (((Q.flow_direction (L := m*n) c v).smul_left β).add_left
      ((Q.flow_direction (shift c) v).smul_left s)).map (cellMap d m n)
  · intro n _ hn s
    rw [← hH hn, ← hW hn, ← hY hn, ← tilt_reindex, gibbs_change]
    exact gibbs_charge (fun a => ((Q.flow_spin c a).smul_left β).add_left
      ((Q.flow_spin (shift c) a).smul_left s)) v 1

/-- The spin-current response along the successor direction. -/
def thermodynamicDrift (s : ℝ) :=
  limUnder atTop fun n => (Q.countedRing hc β v n).drift β (m*n : ℕ) s

theorem drift_limit {s : ℝ} (hs : |s| < 1/2) :
    Tendsto (fun n => (Q.countedRing hc β v n).drift β (m*n : ℕ) s)
      atTop (𝓝 (Q.thermodynamicDrift hc β v s)) :=
  (Q.drift_geometric hc β v).1.limit (abs_lt.mp hs)

theorem drift_derivative {s : ℝ} (hs : |s| < 1/2) :
    HasDerivAt (Q.thermodynamicDrift hc β v)
      (limUnder atTop fun n => deriv ((Q.countedRing hc β v n).drift β (m*n : ℕ)) s) s := by
  obtain ⟨hf,hg,hd⟩ := Q.drift_geometric hc β v
  exact hf.hasDerivAt isOpen_Ioo hg (hd.mono fun _ hn x _ => hn x) (abs_lt.mp hs)

theorem drift_derivative_limit {s : ℝ} (hs : |s| < 1/2) :
    Tendsto (fun n => deriv ((Q.countedRing hc β v n).drift β (m*n : ℕ)) s)
      atTop (𝓝 (deriv (Q.thermodynamicDrift hc β v) s)) := by
  rw [(Q.drift_derivative hc β v hs).deriv]
  exact (Q.drift_geometric hc β v).2.1.limit (abs_lt.mp hs)

/-- To use a separate formula for the limiting drift, it is enough
to identify the thermodynamic values on a neighbourhood of zero. -/
theorem drift_derivative_of_values {u : ℝ → ℝ}
    (hu : ∀ᶠ s in 𝓝 0, Tendsto (fun n => (Q.countedRing hc β v n).drift β (m*n : ℕ) s)
      atTop (𝓝 (u s))) :
    Tendsto (fun n => deriv ((Q.countedRing hc β v n).drift β (m*n : ℕ)) 0)
      atTop (𝓝 (deriv u 0)) := by
  have he : u =ᶠ[𝓝 0] Q.thermodynamicDrift hc β v :=
    hu.mono fun _ hs => hs.limUnder_eq.symm
  rw [he.deriv_eq]
  exact Q.drift_derivative_limit hc β v (by norm_num)

end Kpz.Yangian.RationalSquare
