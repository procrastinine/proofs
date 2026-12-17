import Kpz.ThermalPressure.Covariance

/-!
# The first temperature derivative from a finite trace

In the tracial state the Kubo variance is independent of the length
once the transported spin fits in one cell.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology
open Kpz.Yangian.Thermodynamic
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.Profile Kpz.Profile.Cut Kpz.ThermalState.Fusion
open Kpz.ThermalHierarchy Kpz.Profile.Cut.Jet

variable {d N k m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    {Q : RationalSquare V} {site i : RowIndex k}
    {α : Type} [Fintype α] [DecidableEq α] {A : Rep G α}
    {J I L : Type} [Fintype J] [Fintype I] [Fintype L]
    {D : ℕ} {b : ℂ}


open Set
namespace Kpz.ThermalPressure
open Kpz.ThermalDefect.Slots



variable (Q : RationalSquare V) (v : Fin N → ℝ) {x : Coeff m} {c : Flows}
    (hv : V.act v ≠ 0) (hb : b * N = ((∑ i, (v i)^2 : ℝ) : ℂ))


lemma trivial_chain (m : ℕ) [NeZero m] (n : ℕ) :
    chainH (Q.cellEnergy (fits (0 : Coeff m))) n = 0 := by
  have he : (Q.cellEnergy (fits (0 : Coeff m))).h = 0 := by
    change toCfg ((Q.localTerm _).bond) = 0
    have hb : (Q.localTerm (Nat.le_of_succ_le (fits (0 : Coeff m)))).bond = 0 := by
      simp [LocalTerm.bond,RationalSquare.localTerm]
    rw [hb]
    rfl
  simp [chainH,Bond.HZ,Bond.bondF,he]

lemma trace_gibbs {ι : Type} [Fintype ι] [DecidableEq ι] (X : Mat ι) :
    gibbs 0 1 X = ntr X := by
  simp [gibbs,ThermalState.weight,partition,NormedSpace.exp_zero,ntr,div_eq_inv_mul]

theorem endVariance_trace (x : Coeff m) :
    endVariance Q v x 0 =
      (ntr (endColour Q v m x.val * endColour Q v m x.val)).re := by
  have he := endVariance_limit Q v x 0
  rw [zero_smul] at he
  refine tendsto_nhds_unique he (tendsto_const_nhds.congr fun n => ?_)
  rw [trivial_chain,kubo_of_commute _ _ _ _ (Commute.zero_left _),trace_gibbs,
    leftTerm_response Q v (fits x),loc_mul_loc,ntr_loc]
  rfl

include hv hb in
theorem temperature_first (site : RowIndex k) (x : Coeff m) :
    deriv (timeFactor site Q b x) 0 =
      -(ntr (endColour Q v m x.val * endColour Q v m x.val)).re / k := by
  rw [trace_slope Q v hv hb,endVariance_trace]
