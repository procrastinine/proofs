import Kpz.ThermalPressure.FirstBond

/-!
# The equilibrium derivative for the energy current plus exchange

The first two interaction coordinates require only a two-site trace.
The resulting expression is quadratic in the exchange strength and
has no mixed term.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.Operator Kronecker MatrixOrder ComplexOrder Topology
open Kpz.Yangian.Thermodynamic
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.Profile Kpz.Profile.Cut Kpz.ThermalState.Fusion
open Kpz.ThermalHierarchy Kpz.Profile.Cut.Jet

variable {d N k m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    {Q : RationalSquare V} {site i : RowIndex k}
    {α : Type} [Fintype α] [DecidableEq α] {A : Rep G α}
    {J I L : Type} [Fintype J] [Fintype I] [Fintype L]
    {D : ℕ} {b : ℂ}


namespace Kpz.ThermalPressure

open Kpz.Yangian.BoundaryRow Kpz.Experiment
open Fin.NatCast

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  (Q : RationalSquare V) (v : Fin N → ℝ) {c : Flows}


omit [DecidableEq ι] in
lemma two_coefficients (F : ℝ → Mat ι) (h : ℝ) :
    BoundaryRow.coefficients (ThermalHierarchy.axis 1 + h • ThermalHierarchy.axis 0) F =
      deriv F 0 + h • F 0 := by
  change (Finsupp.linearCombination ℝ (BoundaryRow.jet F)) _ = _
  rw [map_add,map_smul]
  simp [ThermalHierarchy.axis,BoundaryRow.jet]
  rfl

lemma pair_square (q : One d) (h : ℝ) (m : ℕ) [NeZero m] :
    BoundaryRow.coefficients (ThermalHierarchy.axis 1 + h • ThermalHierarchy.axis 0) (transported Q m m q) =
      Ad (walk Q (0:Fin m) m 0)
        (thA 0 (spinFlux Q.h8 q + (h:ℂ) • auxHom (Fin d) (Fin d) q)) := by
  rw [two_coefficients,(transported_flux Q q m).2,map_add,map_smul,Ad_add]
  unfold Ad
  rw [Matrix.mul_smul,Matrix.smul_mul,Complex.coe_smul,thA_aux]
  rfl

lemma trace_flux_cancel (X H : Mat ι) :
    ntr ((Complex.I • adM X H) * X) = 0 := by
  rw [ad_apply,Matrix.smul_mul,Matrix.sub_mul,ntr_smul,ntr_sub,
    Matrix.mul_assoc X H X,ntr_mul_comm X,sub_self,mul_zero]

lemma trace_flux_add (X H : Mat ι) (h : ℂ) :
    ntr ((Complex.I • adM X H + h • X) * (Complex.I • adM X H + h • X)) =
      ntr ((Complex.I • adM X H) * (Complex.I • adM X H)) + h^2 * ntr (X * X) := by
  let Z := Complex.I • adM X H
  have hh : ntr (Z * X) = 0 := trace_flux_cancel X H
  have hh' : ntr (X * Z) = 0 := (ntr_mul_comm _ _).trans hh
  change ntr ((Z+h • X)*(Z+h • X)) = ntr (Z*Z) + _
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,ntr_add,ntr_smul,hh,hh']
  ring

lemma ntr_Ad_square {U : Mat ι} (hu : U * Uᴴ = 1) (X : Mat ι) :
    ntr (Ad U X * Ad U X) = ntr (X * X) := by
  have he := mul_eq_one_comm.mp hu
  simp only [Ad, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U,he,Matrix.one_mul,ntr_mul_comm U,
    Matrix.mul_assoc,Matrix.mul_assoc,he,Matrix.mul_one]

lemma moved_square (h : Periodic.width c ≤ m) (q : One d) :
    let X := firstMap Q m c ((-Complex.I) • q)
    let W := BoundaryRow.coefficients c (transported Q m m q)
    ntr (X * X) = ntr (W * W) := by
  dsimp only
  rw [moved_coefficient Q h q]
  let f := (siteHom (Fin d) (Cfg d m)).comp (encode d m).symm.toAlgHom
  let X := firstMap Q m c ((-Complex.I) • q)
  change ntr (X * X) = ntr (f X * f X)
  rw [← map_mul f,ntr_hom]


theorem two_charge_trace (q : One d) (h : ℝ)
    (hc : Periodic.width (ThermalHierarchy.axis 1 + h • ThermalHierarchy.axis 0) ≤ m) :
    let c := ThermalHierarchy.axis 1 + h • ThermalHierarchy.axis 0
    let X := firstMap Q m c ((-Complex.I) • q)
    ntr (X * X) = ntr (spinFlux Q.h8 q * spinFlux Q.h8 q) + (h:ℂ)^2 * ntr (q*q) := by
  refine (moved_square Q hc q).trans ?_
  rw [pair_square Q q h m,ntr_Ad_square (walk_unit Q (0:Fin m) m 0),
    ← map_mul (thA (0:Fin m)),ntr_hom,spinFlux,trace_flux_add,
    ← map_mul (auxHom (Fin d) (Fin d)),ntr_hom]

def currentVariance (h : Two d) (q : One d) := (ntr (spinFlux h q * spinFlux h q)).re

theorem two_charge_variance (x : Coeff m) (h : ℝ)
    (hc : x.val = ThermalHierarchy.axis 1 + h • ThermalHierarchy.axis 0) :
    endVariance Q v x 0 = currentVariance Q.h8 (V.act v) +
      h^2 * (V.cT * ∑ i, (v i)^2) := by
  have hm : Periodic.width x.val ≤ m := Nat.le_of_succ_le (fits x)
  rw [endVariance_trace,endColour,hc]
  rw [hc] at hm
  rw [two_charge_trace Q (V.act v) h hm,Kpz.LaxChain.ntr_act_mul_act,
    ← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.add_re,Complex.ofReal_re]
  rfl

end Kpz.ThermalPressure
