import Kpz.ThermalCells.ZeroWave
import Kpz.YangianEnergy.Drift
import Kpz.ThermalTransport.State

/-!
# Current comparison for finite linear combinations of the hierarchy

Blocking a fixed number of sites produces a two-cell interaction and
a two-cell density of the total current. The covariance per cell is
divided by the number of sites in one cell. Its finite-ring analogue
needs no centering correction because the spin current has zero mean.
-/

noncomputable section

open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.Singlet Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalHierarchy
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

namespace Kpz.Yangian.RationalSquare

open Cells Periodic

variable {N d m n : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ) (β : ℝ)

def cellEnergy := openBond (Q.localTerm (Nat.le_of_succ_le hc)).bond_herm

def cellLimit := GibbsLimit.canonical (Q.cellEnergy hc) β

def cellCurrent :=
  (Q.cellLimit hc β).form.embed (bondDensity (Q.currentTerm hc v).bond)

/-- Current covariance per microscopic site, in the equilibrium
representation of the blocked interaction. -/
def cellCorrelation (t : ℝ) :=
  ((Q.cellLimit hc β).equilibrium.phi
    (Q.cellCurrent hc v β) (Q.cellCurrent hc v β) 0 t).re / (m:ℝ)

lemma current_mean [NeZero n] (hn : 4 ≤ n) :
    gibbs (Periodic.hamiltonian hn (Q.localTerm (show width c ≤ m by omega)).bond) β
      (Periodic.hamiltonian hn (Q.currentTerm hc v).bond) = 0 := by
  rw [← Q.flow_grouped _ hn,← Q.current_grouped hc v hn,gibbs_change]
  exact gibbs_totalCurrent (Q.flow_spin c) (Q.flowDensity_spin c) v β

theorem counted_connected [NeZero n] (hn : 4 ≤ n) (t : ℝ) :
    (Q.countedRing hc β v n).autocorrelation β (m*n : ℕ) t =
      (Periodic.extensive hn (Q.localTerm (show width c ≤ m by omega)).bond
        (Q.currentTerm hc v).bond (Q.currentTerm hc v).bond β t).re / (m:ℝ) := by
  rw [Q.counted_autocorrelation hc β v hn,Periodic.extensive,connected,
    Q.current_mean hc v β hn,zero_mul,sub_zero]
  dsimp only
  rw [← Complex.ofReal_natCast,Complex.div_ofReal_re,div_div,Nat.cast_mul,mul_comm (m:ℝ)]

theorem compare_currents :
    ∃ (r : ℝ) (ε : ℕ → ℝ), 0 < r ∧
      Tendsto (fun n : ℕ => ((m*n:ℕ):ℝ)*ε n) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ s, 0 ≤ s → r*s ≤ (m*n : ℕ) →
        |(Q.countedRing hc β v n).autocorrelation β (m*n : ℕ) s -
          Q.cellCorrelation hc v β s| ≤ ε n := by
  let W := (Q.currentTerm hc v).bond
  let h := Q.localTerm (show width c ≤ m by omega)
  obtain ⟨D⟩ := Comparison.exists_comparison h.bond_herm β
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos _)
  have hp := speedFor_pos D.pos
  refine ⟨m*(128*speedFor D.K),fun n => D.costAt W W n / m,by positivity,?_,?_⟩
  · refine (D.weighted_cost W W).congr (fun n => ?_)
    rw [Nat.cast_mul]
    field_simp
  · filter_upwards [eventually_ge_atTop 64] with n hn s hs ht
    have : NeZero n := ⟨by omega⟩
    have hv : 128*speedFor D.K*s ≤ (n:ℝ) := by
      rw [Nat.cast_mul,mul_assoc] at ht
      exact le_of_mul_le_mul_left ht hm
    have he := D.zero_wave (Q.cellLimit hc β) (show 4 ≤ n by omega)
      W W (Q.currentTerm hc v).bond_herm hn hs hv
    rw [Q.counted_connected hc v β (by omega),cellCorrelation,← sub_div,abs_div,
      abs_of_pos hm,← Complex.sub_re]
    exact div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans he) hm.le

theorem lower_of_cell {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {E : Equilibrium F} (A : Charge E) {M : Flows → ℝ} {C : ℝ}
    (S : Static M (Q.susceptibility v) C) (R : Regular M) (hc' : c ≠ 0)
    (he : ∀ t, Q.cellCorrelation hc v β t = (E.phi A.j A.j 0 t).re) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ t in atTop, b*t ≤ A.correlation.moment 2 t := by
  obtain ⟨r,ε,hr,hε,hlim⟩ := Q.compare_currents hc v β
  refine Q.lower_of_static (β:=β) v A hc S R hc' hr hε ?_
  filter_upwards [hlim] with n hn s hs ht
  rw [← he]
  exact sub_le_iff_le_add'.mp (le_trans (le_abs_self _) (hn s hs ht))

end Kpz.Yangian.RationalSquare
