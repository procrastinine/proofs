import Kpz.ThermalCorrected.ProductMark
import Kpz.ThermalCorrected.RowWaves

/-!
# The marked coefficients of a current at zero inverse temperature

With the field acting independently at each site, the physical
current has zero mean on every free interval. Its coefficient
against the corrected charge is the same as for an interval with
a field on every site.
-/

noncomputable section
open Matrix Finset Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Experiment
open Kpz.Yangian.Periodic Kpz.Yangian.Thermodynamic

namespace Kpz.ThermalState

open Kpz.Yangian.Corrected Kpz.ThermalTransport.FiniteRow
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n i : ℕ} [NeZero d] {η : Bond d} {S : Cartesian (One d)}
  {p q : One d} {H X : Obs d n} {γ : Type} [Fintype γ] [DecidableEq γ]

open Kpz.ThermalTransport.FiniteRow.SpinMoment

theorem product_silent (η : Bond d) (hp : pᴴ = p) (hs : Commute p q) :
    Silent (rightField hp) 1 (η.jcur2 q) := by
  intro l i hi
  simpa only [mul_one] using local_current_zero η hi (rightField_site hp hs _)
    (Commute.one_right _) 1

theorem product_spin (η : Bond d) (hp : pᴴ = p) (hs : Commute p q)
    (hi : i+2 ≤ n+1) :
    gibbs ((rightField hp).HZ 0 (n+1)) 1
      (padL d 0 (n+1) i 2 (η.jcur2 q) * Block.sumSpin q (n+1)) = 0 :=
  local_current_zero η hi (rightField_site hp hs _) (site_total (Commute.refl _) _) 1

theorem product_limits {m r : ℕ} {κ : ℝ} {P : Pattern S γ} {f : Completion S}
    (hη : Isotropic η S) (hc : η.Conserves p) (hp : P.Neutral p)
    (hB : P.Boundary η f κ m) (hw : ∀ c, (P.tagged κ).width c ≤ r) :
    MarkLimits (P.tagged κ) (rightField hp.minus) 1 (η.jcur2 (S 2))
      (hp.overlap f κ η 0) where
  herm := η.jcur2_conjTranspose (hη.herm 2)
  spin := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with i hi
    rw [pairValue,whole_spin,product_spin η hp.minus (hp.spin 2).neg_left (by omega)]
  charge := by
    refine (hp.overlap_limit hη hc hB hw 0).congr' ?_
    filter_upwards [eventually_ge_atTop (r+1)] with i hi
    have h₁ : 1 ≤ i := by omega
    have h₂ : Kpz.ThermalState.current (η.HZ 0 (2*i+1)) (left (centralCut i) (S 2)) =
        padL d 0 (2*i+1) i 2 (η.jcur2 (S 2)) := by
      rw [cut_succ h₁,current_bond (hη.conserves 2)]
    have h₃ : (P.tagged κ).charge (2*i+1) = P.charge (2*i+1) +
        (κ:ℂ) • Block.sumSpin (S 2) (2*i+1) := by
      rw [Pattern.charge,Pattern.charge,P.tagged_corrected κ 0 _ le_rfl,whole_spin]
    rw [pairValue,h₂,rightField_full hp.minus,
      remove_first P (r:=r) (fun c => hw (some c)) hp.minus
        (fun a => (hp.spin a).neg_left) η h₁ (by omega) (by omega),
      h₃,Matrix.mul_add,Matrix.mul_smul,gibbs_add,gibbs_smul,
      product_spin η hp.minus (hp.spin 2).neg_left (by omega),mul_zero,add_zero]

end Kpz.ThermalState
