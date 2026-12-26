import Kpz.ThermalPressure.KernelStatic
import Kpz.ThermalPressure.KernelRecover

/-!
# Resolution of the static frequency

The derivative of the thermal weights in the direction of the first flow gives a weight whose
frequency has no derivatives: it is the phase of the row at zero rapidity, that is, minus the
momentum conjugate to the shift by one site.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy MeasureTheory
open scoped ComplexConjugate ENNReal

namespace Kpz.ThermalPressure.Kernel

section Direction
open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell Kpz.Profile.Scatter
open Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots
variable {k d N m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N}
  {V : LaxFamily.Rep G (Fin d)} {Q : RationalSquare V} {c : Flows}

/-- At the origin of any line through `c` the partition ratios are those of the constant line. -/
lemma ratios_base (rows : RowIndex k → SpectralRow Q) (x y : Coeff m) (hc : width c + 1 ≤ m)
    (hx : x.val = c) : ratios (affine Q x y) rows 0 = ratios (still hc) rows 0 := by
  funext j u
  change (((rows j).curve (affine Q x y)).row 0 u).z
      (affineBond (Q.cellEnergy (affine Q x y).base) (Q.cellEnergy (affine Q x y).direction) 0) =
    (((rows j).curve (still hc)).row 0 u).z
      (affineBond (Q.cellEnergy (still hc).base) (Q.cellEnergy (still hc).direction) 0)
  rw [still_value,still_value]
  subst hx
  unfold Row.z Curve.row SpectralRow.curve
  simp only [affine,still,Complex.ofReal_zero,zero_smul,add_zero]

lemma tilt_base (rows : RowIndex k → SpectralRow Q) (M : Family k) (x y : Coeff m)
    (hc : width c + 1 ≤ m) (hx : x.val = c) :
    tiltJet (ratios (affine Q x y) rows) M x.val y.val 0 0 =
      tiltJet (ratios (still hc) rows) M c c 0 0 := by
  unfold tiltJet
  simp only [jets,affineJet,Matrix.cons_val_zero,ratios_base rows x y hc hx,hx,zero_smul,add_zero]

end Direction

section Physical
open Kpz.Profile Kpz.Profile.Scatter.Cell Kpz.Profile.Scatter
open Kpz.ThermalDefect.Slots Kpz.ThermalDefect.Slots.Rectangular
open Kpz.Profile.Scatter.RectangleModule

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  {hS : IsDefiningSU S} {site : RowIndex d}
  {D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)}
  {F : PhysicalFamily (square D hS (rank_bound site)) site} {T : Fusion.AtomTable}
  {m : ℕ} [NeZero m] {c : Flows} {hc : Periodic.width c + 1 ≤ m}
  {g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1} {v : Fin n → ℝ}
  {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {ρ : C(Ω,ℂ) →⋆ₐ[ℂ] (g.form.H →L[ℂ] g.form.H)}

/-- The weight of a second flow `e` for the physical rows at the flows `c`: the derivative of the
thermal weights in the direction of `e`. -/
abbrev flowWeight (F : PhysicalFamily (square D hS (rank_bound site)) site) (T : Fusion.AtomTable)
    (hc : Periodic.width c + 1 ≤ m) {e : Flows} (h₁ : Periodic.width e + 1 ≤ m) : Fusion.Family d :=
  tiltJet (ratios (affine (square D hS (rank_bound site)) (point hc) (point h₁)) F.rows)
    (Fusion.siteSource site T (fun _ _ => 0)) c e 0 1

/-- The coefficient of the leading part of the weight of a second flow. -/
abbrev flowFactor (site : RowIndex d) (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1))
    (hS : IsDefiningSU S) (hc : Periodic.width c + 1 ≤ m) {e : Flows}
    (h₁ : Periodic.width e + 1 ≤ m) : ℝ :=
  deriv (speed site (affine (square D hS (rank_bound site)) (point hc) (point h₁)) (factor d)) 0

/-- The kernel identity and the weight law in the direction of a second flow, with the weight of
the vertical channel of the fusion limit at the flows `c`. -/
theorem flow_chart (hF : Canonical hS D F) (hT : F.spectrum T) {e : Flows}
    (h₁ : Periodic.width e + 1 ≤ m) :
    KernelIdentity site (Rows.tiltWeight F T hc) (flowWeight F T hc h₁) e 0 ∧
    WeightLaw (Rows.tiltWeight F T hc) (flowWeight F T hc h₁) 0
      ((flowFactor site D hS hc h₁ : ℝ) : ℂ) := by
  have h := charts hS D F hF
  have ht := probe_trace (hS := hS) (D := D) (F := F)
  have hk := chart_kernel h ht hT.sourceModel hT.siteLaw
    (affine (square D hS (rank_bound site)) (point hc) (point h₁)) 0
  have hw := (chart_system h ht hT.sourceModel hT.siteLaw
    (affine (square D hS (rank_bound site)) (point hc) (point h₁)) 0).1
  have hP : mixedWeight (tiltJet (ratios (affine (square D hS (rank_bound site)) (point hc)
      (point h₁)) F.rows) (Fusion.siteSource site T (fun _ _ => 0)) c e 0 0) =
      Rows.tiltWeight F T hc := by
    exact congrArg mixedWeight (tilt_base F.rows _ (point hc) (point h₁) hc rfl)
  simp only at hk hw
  change KernelIdentity site (mixedWeight (tiltJet _ _ c e 0 0)) _ e 0 at hk
  change WeightLaw (mixedWeight (tiltJet _ _ c e 0 0)) _ 0 _ at hw
  rw [hP] at hk hw
  exact ⟨hk,hw⟩

end Physical

end Kpz.ThermalPressure.Kernel
