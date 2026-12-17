import Kpz.ThermalPressure.SingleProbe
import Kpz.ThermalPressure.ColourEnergy

/-!
# The end variance and the signed time coefficient

Only the background depends on the temperature. The observable at the
end is formed from the unscaled interaction. The normalization of the
colour is its squared Euclidean length in the orthonormal Lie basis.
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


/-- The Kubo second moment of the transported spin. Its mean is zero. -/
def endVariance (x : Coeff m) (β : ℝ) :=
  2 * (atColour Q (affine Q 0 x) v β).re

theorem endVariance_limit (x : Coeff m) (β : ℝ) :
    Tendsto (fun n : ℕ =>
      (kubo (chainH (Q.cellEnergy (fits (β • x))) n) 1
        (Q.leftTerm v x.val m n) (Q.leftTerm v x.val m n)).re)
      atTop (𝓝 (endVariance Q v x β)) := by
  let η := Q.cellEnergy (fits (β • x))
  have h := (Complex.continuous_re.tendsto _).comp (bare_kubo η η (endColour Q v m x.val) 0)
  simp [Function.comp_def,Complex.mul_re] at h
  rw [endVariance,atColour_eval]
  exact h.congr fun n => by
    rw [leftTerm_response Q v (fits x)]
    rfl

include hv hb

lemma endVariance_eq (x : Coeff m) (β : ℝ) :
    endVariance Q v x β = 2 * directionValue (affine Q 0 x) b β := by
  rw [endVariance,directionValue,direction_colour Q v hv hb]

theorem time_from_variance (site : RowIndex k) (x : Coeff m) (β : ℝ) :
    timeFactor site Q b x β =
      (Fusion.ratio k (site.1.val+1) (site.2+1)).re * x.val 0 -
        β / k * endVariance Q v x β := by
  rw [timeFactor_formula,endVariance_eq Q v hv hb]
  ring

theorem trace_slope (site : RowIndex k) (x : Coeff m) :
    deriv (timeFactor site Q b x) 0 = -endVariance Q v x 0 / k := by
  rw [timeFactor_deriv_zero,endVariance_eq Q v hv hb]
  ring

variable {P : PhysicalFamily Q site} {A : ∀ i, Rep G (P.rows i).Aux}

theorem probe_variance (h : ∀ i, Chart (P.rows i) (A i) i D)
    (g : ∀ i, SwapChart (A i))
    (ht : ∀ i j l, ntr ((A i).T j * (A i).T l) = if j=l then (variance i:ℂ)*b else 0)
    (x : Coeff m) (β : ℝ) (i : RowIndex k) :
    Tendsto (fun u : ℝ => (quadratic i u ^ 2 / (variance i:ℂ) *
      Complex.log (ratios (affine Q 0 x) P.rows β i u)).re) atTop
      (𝓝 (β^2 / 2 * endVariance Q v x β)) := by
  have he := (Complex.continuous_re.tendsto _).comp (one_probe h g ht (affine Q 0 x) β i)
  have e : (affine Q 0 x).a = 0 := rfl
  rw [endVariance_eq Q v hv hb,show β^2 / 2 * (2 * directionValue (affine Q 0 x) b β) =
    endValue (affine Q 0 x) b β by rw [end_scale e]; ring]
  exact he

end Kpz.ThermalPressure
