import Kpz.ThermalCorrected.NeutralRows
import Kpz.ThermalCorrected.ProductLimits
import Kpz.ThermalCorrected.PatternResponse

/-!
# The response bound at zero inverse temperature in a fixed field

The physical row preserves the product Gibbs weights. To estimate its
response, the field is assigned to the right member of each bond and
the missing first-site field is included as the end correction.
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



variable {ψ : One d}

lemma product_end (hp : ψᴴ = ψ) (w s n : ℕ) :
    EndTerm (w+1) (siteHom (SymIdx 2 s) (Cfg d (n+1)) (loc 0 ψ)) ‖ψ‖ where
  past j hj := by
    apply Kpz.Rows.Gate.SU_comm_siteHom
    exact comm_loc_of_ne (by
      simp only [endSite,Bool.false_eq_true,ite_false] at hj
      intro h
      subst j
      simp at hj) ψ
  herm := by rw [conjTranspose_siteHom,conjTranspose_loc,hp]
  bound := (norm_siteHom _ _).trans (Kpz.Experiment.norm_loc_op_le _ _)

theorem product_prepared (hη : Isotropic η S) (hB : P.Boundary η f κ m)
    (h : (P.tagged κ).Passes r) (hw : ∀ c, (P.tagged κ).width c ≤ r)
    (hc : η.Conserves ψ) (hp : P.Neutral ψ)
    (h₁ : Commute ψ f.first) (h₂ : Commute ψ f.last) :
    Prepared h hw hB hη (some ψ) (rightField hp.minus) ‖-ψ‖ := by
  intro s w L p b u hR hpos hr₀ hr hm hL hx hu k
  let n := edges (sampleRadius s)
  let A := SymIdx 2 s
  let D := fieldMatrix η ψ A n
  let Y := siteHom A (Cfg d (n+1)) (loc 0 (-ψ))
  have he : D = Auxiliary.free (rightField hp.minus) A n + Y := by
    rw [show D = fieldMatrix η ψ A n from rfl,fieldMatrix,rightField_full hp.minus,map_add]
    exact add_comm _ _
  refine ⟨?_,Y,he,product_end hp.minus _ _ _,fun i => ?_⟩
  · refine ⟨hp.real,hc,?_,?_,?_⟩
    · exact fieldMatrix_comm_of_total (hp.enter hu h hw hR.disc h₁ w n) η
    · exact fieldMatrix_comm_of_total (hp.leave hu h hw hR.disc h₂ w n (n+1)) η
    · exact fieldMatrix_comm_of_total ((hp.tagged κ).row h hw hR.disc hu (n+1) 0 (n+1) w) η
  · exact Commute.add_right (aux_site_comm _ _).symm
      ((site_total (hp.spin i).neg_left _).map (siteHom A _))

lemma right_isotropic (hη : Isotropic η S) (hp : P.Neutral ψ) :
    Isotropic (rightField hp.minus) S :=
  ⟨hη.herm,hη.vector,fun i => rightField_conserves hp.minus (hp.spin i).neg_left⟩

theorem product_large (hη : Isotropic η S) (hB : P.Boundary η f κ m)
    (h : (P.tagged κ).Passes r) (hw : ∀ c, (P.tagged κ).width c ≤ r)
    (hc : η.Conserves ψ) (hp : P.Neutral ψ)
    (h₁ : Commute ψ f.first) (h₂ : Commute ψ f.last)
    (hv : S 2 ≠ 0) (hn : hp.overlap f κ η 0 ≠ 0) :
    LargeWaves η (S 2) 1 (some ψ) := by
  have hξ := right_isotropic hη hp
  have hχ := (GibbsLimit.canonical (rightField hp.minus) 1).susceptibility_positive
    (S 2) (hη.basis_trace 2) hv
  rw [static_eq _ (hη.herm 2) (hξ.basis_zero 2 1)] at hχ
  exact (response_of_limits hη hB h hw hξ (product_prepared hη hB h hw hc hp h₁ h₂)
    (product_limits hη hc hp hB hw)
    (product_silent η hp.minus (hp.spin 2).neg_left) hχ).large (hη.conserves 2)
      (div_ne_zero hn (by positivity))

end Kpz.ThermalTransport.FiniteRow
