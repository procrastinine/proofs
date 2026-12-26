import Kpz.ThermalCorrected.PatternFlux
import Kpz.YangianRange.SpinPad

/-!
# A field commuting with the corrections

A one-site field can be added to the Hamiltonian without changing
the boundary identity. Each spin commutes with the field at its site,
and each correction commutes with the sum of the fields on its support.
-/

noncomputable section
namespace Kpz.ThermalTransport.FiniteRow

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian
open Kpz.Yangian.Corrected.Window SpinMoment Kpz.ThermalState.Block
open Matrix Finset Filter Topology
open scoped Kronecker Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n m r : ℕ} [NeZero d] {S : Cartesian (One d)} {η : Bond d}
  {γ : Type} [Fintype γ] [DecidableEq γ] {P : Pattern S γ} {f : Completion S} {κ : ℝ}

namespace Pattern

structure Neutral (P : Pattern S γ) (p : One d) : Prop where
  real : pᴴ = p
  spin : ∀ i, Commute p (S i)
  term : ∀ c i, Commute (sumSpin p (P.width c)) (P.term c i)

variable {p : One d} (hp : P.Neutral p)
include hp

omit [Fintype γ] [DecidableEq γ] in
theorem Neutral.site (n x : ℕ) (a : Fin 3) :
    Commute (sumSpin p n) (P.family n |>.S x a) := by
  change Commute _ (spinAt S n x a)
  rw [spinAt]
  split
  · exact (site_total (hp.spin a).symm _).symm
  · exact Commute.zero_right _

omit [Fintype γ] [DecidableEq γ] in
theorem Neutral.translate (n : ℕ) (i : γ × ℕ) (a : Fin 3) :
    Commute (sumSpin p n) ((P.family n).z i a) := by
  change Commute _ (P.place n i a)
  rw [place]
  split
  · rename_i h
    rw [commute_iff_eq,← sub_eq_zero,← ad_apply,Kpz.Yangian.Range.sumSpin_ad h,
      ad_eq_zero (hp.term i.1 a).eq,map_zero]
  · exact Commute.zero_right _

omit [Fintype γ] [DecidableEq γ] in
theorem Neutral.corrected (n : ℕ) (t : Finset (γ × ℕ)) (a : Fin 3) :
    Commute (sumSpin p n) ((P.family n).corrected t 0 n a) := by
  simp only [Family.corrected,Family.Z,pairs,Pi.add_apply,Finset.sum_apply,one_smul]
  apply Commute.add_right
  · refine Commute.sum_right _ _ _ fun y _ => Commute.sum_right _ _ _ fun x _ => ?_
    fin_cases a <;> simp only [cross] <;>
      exact ((hp.site n x _).mul_right (hp.site n y _)).sub_right
        ((hp.site n x _).mul_right (hp.site n y _))
  · exact Commute.sum_right _ _ _ fun i _ => hp.translate n i a

end Pattern
end Kpz.ThermalTransport.FiniteRow
