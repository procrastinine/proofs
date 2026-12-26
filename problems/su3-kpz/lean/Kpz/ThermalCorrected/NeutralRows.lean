import Kpz.ThermalCorrected.NeutralField
import Kpz.ThermalCorrected.PatternEnds
import Kpz.ThermalCorrected.StateView

/-!
# Rows preserving a chemical field

Every term of a neutral pattern commutes with the total field.
This symmetry extends through the interval operators, their
products and the two derivatives at the ends of a row.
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



namespace Pattern.Neutral

variable {ψ : One d} (hp : P.Neutral ψ) {p s L l k e : ℕ} {b u : ℝ}
include hp

omit [Fintype γ] [DecidableEq γ] in
lemma tagged (κ : ℝ) : (P.tagged κ).Neutral ψ where
  real := hp.real
  spin := hp.spin
  term c i := by
    cases c with
    | some c => exact hp.term c i
    | none =>
      change Commute (sumSpin ψ 1) ((κ:ℂ) • loc (0:Fin 1) (S i))
      exact (site_total (hp.spin i).symm _).symm.smul_right _

lemma away (n l k : ℕ) : (P.family n).Away (P.inside n) l k (sumSpin ψ n) :=
  ⟨fun x _ _ => hp.site n x,fun i _ => hp.translate n i⟩

variable (h : P.Passes r) (hw : ∀ c, P.width c ≤ r) (hR : Ready L (P.size L) b p s)
    (hu : |u| ≤ 1/2)

theorem interval (n l k : ℕ) :
    Commute ((h.units hw hR n).realRows hu l k : Joint (SymIdx 2 s) d n)
      (siteHom (SymIdx 2 s) (Cfg d n) (sumSpin ψ n)) :=
  ((h.units hw hR n).passive (h.tested hw n) (hp.away n l k)
    (x:=(u:ℂ)) (by simpa using hu)).symm

theorem row (n l k e : ℕ) :
    Commute (Window.row (h.steps hw hR hu e n) l k : Joint (SymIdx 2 s) d n)
      (siteHom (SymIdx 2 s) (Cfg d n) (sumSpin ψ n)) := by
  refine product_commute fun j _ _ => ?_
  change Commute (((h.units hw hR n).realRows hu (max l (j-e)) (j+1) : _) *
    (((h.units hw hR n).realRows hu (max l (j-e)) j)⁻¹ :
      unitary (Joint (SymIdx 2 s) d n)).val) _
  exact (hp.interval h hw hR hu _ _ _).mul_left
    (inverse_commute (hp.interval h hw hR hu _ _ _))

omit hp [Fintype γ] [DecidableEq γ] in
lemma site_field (α : Type) [Fintype α] [DecidableEq α] {X : One d} (hc : Commute ψ X)
    (n l : ℕ) :
    Commute (siteHom α (Cfg d (n+1)) (siteOp n l X)) (siteHom α _ (sumSpin ψ (n+1))) := by
  apply Commute.map
  rw [siteOp]
  split
  · exact site_total hc.symm _
  · exact Commute.zero_left _

variable (ht : (P.tagged κ).Passes r) (hw' : ∀ c, (P.tagged κ).width c ≤ r)
  (hR' : Ready L ((P.tagged κ).size L) b p s)

theorem enter (hf : Commute ψ f.first) (e n : ℕ) :
    Commute (ht.enter hw' hR' hu f e n) (siteHom (SymIdx 2 s) _ (sumSpin ψ (n+1))) := by
  have h₀ := (ht.tested hw' (n+1)).end_passive
    ((hp.tagged κ).away (n+1) 0 (0+e)) (by omega) p s (u:ℂ)
  exact start_commutes (h₀.entrance _).symm
    ((hp.tagged κ).interval ht hw' hR' hu _ _ _) (site_field _ hf _ _)

theorem leave (hf : Commute ψ f.last) (e n j : ℕ) :
    Commute (ht.leave hw' hR' hu f e n j) (siteHom (SymIdx 2 s) _ (sumSpin ψ (n+1))) := by
  have h₀ := (ht.tested hw' (n+1)).end_passive
    ((hp.tagged κ).away (n+1) (j-e) j) (by omega) p s (u:ℂ)
  exact stop_commutes (h₀.exitTerm _).symm
    ((hp.tagged κ).interval ht hw' hR' hu _ _ _) (site_field _ hf _ _)

end Pattern.Neutral

lemma fieldMatrix_comm_of_total {ψ : One d} {α : Type} [Fintype α] [DecidableEq α]
    {X : Joint α d (n+1)}
    (h : Commute X (siteHom α (Cfg d (n+1)) (sumSpin ψ (n+1)))) (η : Bond d) :
    Commute X (fieldMatrix η ψ α n) := by
  rw [fieldMatrix,fieldEnergy,zero_smul,zero_sub,map_neg]
  exact h.neg_right

end Kpz.ThermalTransport.FiniteRow
