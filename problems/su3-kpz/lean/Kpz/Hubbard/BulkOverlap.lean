import Kpz.Hubbard.CutKinetic
import Kpz.Hubbard.FirstSite
import Kpz.ThermalCorrected.CrossingMoment
import Kpz.ThermalState.CutLimit

/-!
# The Hubbard charge across a cut

The one-site shifts in the charge cannot straddle the cut, and
precisely one current term can. This leaves the kinetic energy
and the spin correlations between the two half intervals.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalTransport.FiniteRow
open Kpz.Yangian Kpz.Yangian.Corrected
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.Hubbard

variable (U μ β : ℝ)

lemma crossing_hubbard {n : ℕ} (i : Fin n) :
    crossingCorrection ((spinPattern U).tagged (2/U)) i.succ =
      padL 4 0 (n+1) i.val 2 (bondTerm U 2) := by
  let P := (spinPattern U).tagged (2/U)
  let F := P.family (n+1)
  let t := F.active (P.inside (n+1)) 0 (n+1)
  have he : t.filter (fun j => F.lo j < i.succ.val ∧ i.succ.val < F.hi j) =
      {(some (),i.val)} := by
    ext ⟨c,x⟩
    simp only [t,Finset.mem_filter,Cartesian.Family.active,Pattern.mem_inside,mem_singleton]
    change (x+P.width c ≤ n+1 ∧ 0 ≤ x ∧ x+P.width c ≤ n+1) ∧
      x < i.val+1 ∧ i.val+1 < x+P.width c ↔ (c,x) = (some (),i.val)
    cases c with
    | none => rw [show P.width none = 1 from rfl]; simp
    | some u =>
      cases u
      rw [show P.width (some ()) = 2 from rfl]
      simp only [Prod.mk.injEq,true_and]
      omega
  change (∑ j ∈ t.filter (fun j => F.lo j < i.succ.val ∧ i.succ.val < F.hi j), F.z j 2) = _
  rw [he,sum_singleton]
  have hp : i.val + P.width (some ()) ≤ n+1 := by
    rw [show P.width (some ()) = 2 from rfl]; omega
  exact P.place_fits (some (),i.val) hp 2

theorem overlap_crossing (hU : U ≠ 0) :
    Tendsto (fun n => -(2 * finiteCrossing (hubbard U μ) (spin 2) β n) +
      (-(1/(4*(U:ℂ)))) * gibbs (chainH (hubbard U μ) n) β
        (padL 4 0 (edges n+1) (ThermalState.middle n).val 2 kinetic)) atTop
      (𝓝 ((β:ℂ)*(spinOverlap U μ β:ℂ))) := by
  have h := corrected_bulk (hubbard_isotropic U μ) (spin_boundary U μ hU)
    (r:=2) (fun c => match c with | none => Nat.le_succ 1 | some _ => le_rfl) β
  refine ((tendsto_add_atTop_iff_nat 1).mpr h).congr fun n => ?_
  have hc : centralCut (n+1) = cut n := by
    ext
    simp only [centralCut,cut,ThermalState.middle,Fin.val_succ]
    omega
  rw [hc,cut,crossing_hubbard,cut_kinetic,gibbs_smul]
  rfl


/-- Static expression for the spin overlap in the normalization
where the coefficient of the bond current in the charge is one. -/
theorem spin_bulk_identity (hU : U ≠ 0) :
    β * (U * spinOverlap U μ β) =
      -(bulkValue (hubbard U μ) β kinetic).re / 4 -
        2*U*crossingMoment (spinCorrelation (hubbard U μ) (spin 2)) β := by
  have h := spin_crossing_limit (spin_real 2) ((hubbard_isotropic U μ).basis_zero 2 β)
  have h' := (middle_limit (hubbard U μ) β kinetic).const_mul (-(1/(4*(U:ℂ))))
  have he := tendsto_nhds_unique (overlap_crossing U μ β hU) ((h.const_mul 2).neg.add h')
  have hn : -(1/(4*(U:ℂ))) = ((-(1/(4*U)):ℝ):ℂ) := by push_cast; rfl
  rw [hn] at he
  have hr := congrArg Complex.re he
  simp only [Complex.ofReal_re, Complex.add_re, Complex.neg_re,
    Complex.mul_re, Complex.ofReal_im, Complex.re_ofNat, mul_zero, sub_zero] at hr
  rw [mul_left_comm,hr]
  field_simp
  ring

theorem spin_bulk_formula (hU : U ≠ 0) (hb : β ≠ 0) :
    U * spinOverlap U μ β =
      (-(bulkValue (hubbard U μ) β kinetic).re / 4 -
        2*U*∑' j : ℕ, ((j+1:ℕ):ℝ) * spinCorrelation (hubbard U μ) (spin 2) β (j+1:ℕ)) / β := by
  rw [eq_div_iff hb,mul_comm _ β]
  exact spin_bulk_identity U μ β hU


end Kpz.Hubbard
