import Kpz.ThermalPressure.TwoCharges
import Kpz.Profile.ScatterHolomorphicRLL

/-!
# Trace of the exchange current

For exchange with an arbitrary scalar shift, the current fluctuation
is twice the single-site variance. This also fixes the normalization
of the crossing on the fundamental site.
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


theorem exchange_trace (q : One d) (a : ℂ) :
    currentVariance (swapM + a • 1) q = 2 * (ntr (q*q) - ntr q * ntr q).re := by
  let P : Two d := swapM
  let X := auxHom (Fin d) (Fin d) q
  let Y := siteHom (Fin d) (Fin d) q
  have hx : P * X = Y * P := Scatter.register_swap_left q
  have hp : P * P = 1 := swapM_mul_swapM
  have hc : adM X (P + a • 1) = adM X P := by
    rw [ad_apply,ad_apply,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,Matrix.one_mul,add_sub_add_right_eq_sub]
  have ha : adM P (adM X P) = (Y-X)+(Y-X) := by
    rw [ad_apply,ad_apply,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc P P X,
      Matrix.mul_assoc X P P,hp,Matrix.one_mul,Matrix.mul_one,← Matrix.mul_assoc P X,hx,
      Matrix.mul_assoc Y P P,hp,Matrix.mul_one]
    abel
  have he : ntr (X*X) = ntr (q*q) := by
    change ntr (auxHom _ (Fin d) q * auxHom _ (Fin d) q) = _
    rw [← map_mul,ntr_hom]
  have hy : ntr (X*Y) = ntr q * ntr q := by
    change ntr ((q ⊗ₖ (1:One d)) * ((1:One d) ⊗ₖ q)) = _
    rw [ntr_pair,Matrix.mul_one,Matrix.one_mul]
  change (ntr ((Complex.I • adM X (P + a • 1)) * (Complex.I • adM X (P + a • 1)))).re = _
  rw [hc,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.I_mul_I,ntr_smul,ntr_ad_swap,ha,
    Matrix.mul_add,Matrix.mul_sub,ntr_add,ntr_sub,hy,he]
  simp only [neg_one_mul,Complex.neg_re,Complex.add_re,Complex.sub_re]
  ring

end Kpz.ThermalPressure
