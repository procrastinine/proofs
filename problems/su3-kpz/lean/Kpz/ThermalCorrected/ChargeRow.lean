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
variable {ν : ℕ → ω} {κ : ℝ}


variable [DecidableEq ω] {R : Family ω (Obs d (edges (sampleRadius s)+1))}

lemma window_consistency (ht : F.Tested A r) (hw : F.Windows A L K)
    (U : F.Intervals A L K p s) (hR : Ready L K b p s)
    (h₀ : 1 ≤ w) (ht' : 2*p*r ≤ w) (hL : 2*w+1 ≤ L)
    {hu : |x| ≤ 1/2} (hx : |x| ≤ b/2) (η : Bond d) :
    Consistent (U.realRows hu) w (windowPrice η L p K / (s:ℝ)^p) :=
  (U.consistent ht hw hR h₀ ht' hL hu hx).enlarge
    (div_le_div_of_nonneg_right (Family.price_le _ _ _ (by positivity)) (by positivity))

set_option maxHeartbeats 500000 in
def OpenCharge.row (h : OpenCharge η S R A ν κ m) (ht : R.Tested A r)
    (hw : R.Windows A L K) (U : R.Intervals A L K p s)
    (hR : RowSize η w L p K b s) (hr : 2*p*r+1 ≤ w) (hm : m ≤ w) (hL : 2*w+1 ≤ L)
    (hx : |x| ≤ b/2) (k : ℝ) :
    SingleRow η (S 2) (1+↑(2*w)*‖η.h‖) k s (s^4) ((s^4)^4) := by
  have hu : |x| ≤ 1/2 := by linarith [hR.disc.small]
  have hx' : ‖(x:ℂ)‖ < b := by rw [Complex.norm_real,Real.norm_eq_abs]; linarith [hR.disc.positive]
  have h₀ : 1 ≤ w := by omega
  let X := fun y => R.entrance A p s w y x (ν y)
  let Y := fun y => R.exitTerm A p s w y x (ν (y-1))
  refine SingleRow.of_windows (X:=X) (Y:=Y) (P:=U.realRows hu)
    (Symmetric.spin s 2) _ k (h.toRealSpins.local_rows ht U hu)
    (window_consistency ht hw U hR.disc h₀ (by omega) hL hx η) h₀
    (div_nonneg (windowPrice_nonneg ..) (by positivity)) hR.error zero_le_one
    (by omega : w ≤ 2*w) hR.fits.2 hR.fits.1 (by have := hR.low;omega) hR.price
    hR.block hR.ceiling (h.toRealSpins.entrance ht _ _ _ _ _) (h.toRealSpins.exitTerm ht _ _ _ _ _)
    (herm_fixed _) (herm_fixed _) ?_ (h.toRealSpins.exchange ht _ _ _ _ hR.fits.2 _) ?_
  · intro y _
    exact (ht.placement_size hw hR.disc hR.low (w:=w) (by omega) hx' y y _ _).trans hR.cost
  · intro l j hj hl hu'
    exact h.train ht hw U hR.disc hR.low hx hr hm hl hj (by omega)

end Kpz.ThermalTransport.FiniteRow

