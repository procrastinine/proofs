import Kpz.ThermalPressure.WeightTime
import Kpz.ThermalPressure.TiltCommutation

/-!
# The time weight at zero is the continuous divided difference
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.Profile Kpz.Profile.Cut Kpz.ThermalState.Fusion
open Kpz.ThermalHierarchy Kpz.Profile.Cut.Jet
variable {N m : ℕ} [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
    {Q : RationalSquare V} {c : Flows} {U : ℂ → Term α d} {w : ℂ}
variable {k : ℕ} {i : RowIndex k} {L : Line Q m} {D : ℝ}

variable {site : RowIndex k} {atoms : AtomTable} {edge : ℕ → ℂ → ℂ}
    {rows : RowIndex k → SpectralRow Q} {b : ℂ} {A : ∀ i, Rep G (rows i).Aux}
    {r C t : ℝ}


variable (hm : SourceModel site atoms edge) (hl : SiteLaw rows (siteSource site atoms edge))
include hm hl

theorem dividedTilt_rapid (x : Coeff m) (i : RowIndex k) (u : ℝ) :
    let Z := ratios (affine Q 0 x) rows
    let M := siteSource site atoms edge
    (fun β => species (dividedTilt Z M x.val β) 1 i u) =
      dslope (fun β => species (tiltJet Z M 0 x.val β 0) 1 i u) 0 := by
  let L := affine Q 0 x
  let M := siteSource site atoms edge
  have h := hl.regular L
  have h₀ : tiltJet (ratios L rows) M 0 x.val 0 0 = 0 :=
    tilt_origin (show L.a = 0 from rfl) _ _
  funext β
  by_cases hb : β = 0
  · subst β
    rw [dslope_same,(tilt_rapid_deriv h hm 0 x.val i 0 u).deriv,dividedTilt,ite_eq_left rfl]
  rw [dividedTilt,ite_eq_right hb,dslope_of_ne _ hb,slope_def_module,sub_zero,h₀]
  simp only [species,iteratedDeriv_one,Pi.smul_apply,Pi.zero_apply,deriv_zero,sub_zero]
  have hg := (tiltJet_regular h hm 0 x.val β 0 i u).differentiableAt
  rw [deriv_const_smul _ hg,←Complex.ofReal_inv,Complex.coe_smul]

theorem dividedTilt_continuous (x : Coeff m) (i : RowIndex k) (u : ℝ) :
    Continuous (fun β => species (dividedTilt (ratios (affine Q 0 x) rows)
      (siteSource site atoms edge) x.val β) 1 i u) := by
  rw [dividedTilt_rapid hm hl x i u]
  have hd := fun t => (tilt_rapid_deriv (hl.regular (affine Q 0 x)) hm 0 x.val i t u)
  rw [←continuousOn_univ]
  exact (continuousOn_dslope Filter.univ_mem).mpr
    ⟨(continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn,
    (hd 0).differentiableAt⟩


end Kpz.ThermalPressure
