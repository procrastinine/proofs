import Kpz.ThermalCorrected.ResponseWindow

/-!
# A transported spin from the open-chain commutator test

All dynamical conditions of the finite response follow from local
matrix equations. The remaining observables of the row are a static
spin norm and a static current overlap.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

open Kpz.ThermalCurrent Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Window Weighted
open Kpz.Yangian.Corrected.Cartesian

variable {ω : Type} {l j m w s p L e : ℕ} {K D x b : ℝ} {S : Cartesian (One d)}
  {F : Family ω (Obs d (n+1))} {A : Finset ω}

open Kpz.Yangian.Corrected.Symmetric
variable {ν : ℕ → ω} {κ : ℝ} {f : Completion S}


variable [DecidableEq ω] {R : Family ω (Obs d (edges (sampleRadius s)+1))}

lemma window_consistency (ht : F.Tested A r) (hw : F.Windows A L K)
    (U : F.Intervals A L K p s) (hR : Ready L K b p s)
    (h₀ : 1 ≤ w) (ht' : 2*p*r ≤ w) (hL : 2*w+1 ≤ L)
    {hu : |x| ≤ 1/2} (hx : |x| ≤ b/2) (η : Bond d) (f : Completion S) :
    Consistent (U.realRows hu) w (windowPrice η f L p K / (s:ℝ)^p) :=
  (U.consistent ht hw hR h₀ ht' hL hu hx).enlarge
    (div_le_div_of_nonneg_right (windowPrice_parts η f L p K).2 (by positivity))

set_option maxHeartbeats 500000 in
def OpenCharge.row (h : OpenCharge η S f R A ν κ m) (ht : R.Tested A r)
    (hw : R.Windows A L K) (U : R.Intervals A L K p s)
    (hR : RowSize η f w L p K b s) (hp : 0 < p) (hr₀ : 0 < r) (hr : 2*p*r+1 ≤ w) (hm : m ≤ w) (hL : 2*w+1 ≤ L)
    (hx : |x| ≤ b/2) (hu : |x| ≤ 1/2) (k : ℝ) :
    SingleRow η (S 2) (f.bound+↑(2*w)*‖η.h‖) k s (s^4) ((s^4)^4) := by
  have h₀ : 1 ≤ w := by omega
  have hpos : 0 < edges (sampleRadius s)+1 := Nat.succ_pos _
  refine SingleRow.of_windows (X:=startTerm U hu ν f w) (Y:=stopTerm U hu ν f w) (P:=U.realRows hu)
    (Symmetric.spin s 2) _ k (h.toRealSpins.local_rows ht U hu)
    (window_consistency ht hw U hR.disc h₀ (by omega) hL hx η f) h₀
    (div_nonneg (windowPrice_nonneg ..) (by positivity)) hR.error f.bound_pos.le
    (by omega : w ≤ 2*w) hR.fits.2 hR.fits.1 (by have := hR.low;omega) hR.price
    hR.block hR.ceiling (fun y hy => ?_) (fun y hy => ?_)
    (start_herm U hu ν f w 0) (stop_herm U hu ν f w _) ?_ (h.toRealSpins.start_spin U hu ν f ht hR.fits.2 2) ?_
  · simp only [offset,endSite,Bool.false_eq_true,ite_false] at hy
    exact h.toRealSpins.start_sites U hu ν f ht h₀ 0 (by omega)
  · simp only [offset,endSite,ite_true,Fin.val_last] at hy
    exact h.toRealSpins.stop_sites U hu ν f ht h₀ hpos (by omega)
  · intro y _
    exact (ends_size U hu ν f ht hw hR.disc hR.low (w:=w) (by omega) hx y y).trans (add_le_add hR.cost le_rfl)
  · intro l j hj hl hu'
    exact h.train ht hw U hR.disc hR.low hu hx hp hr₀ hr hm hl hj (by omega)

end Kpz.ThermalTransport.FiniteRow
