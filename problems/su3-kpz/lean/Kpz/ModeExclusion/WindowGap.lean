import Kpz.ModeExclusion.WideWindow
import Kpz.ModeExclusion.SumTest

/-!
# A strict gap on growing windows for every defining exchange chain

This concerns the covariance of the two spatially averaged Wick
squares. Its observation window grows with the microscopic scale.
A conclusion for the finite-dimensional distributions of the
limiting field requires a separate control of the spatial tails.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}
open Kpz.LaxFamily Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Optical
open Kpz.Profile.Cut.Innovation

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n a s : ℕ}
  {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
  (R : RectangleModule ι d a s) (ha₁ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Process Ω}

include ha₁ ha in
theorem gap_of_wide {X : Type*} {l : Filter X} {N M : X → ℕ}
    (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1)
    (hN : Tendsto N l atTop) (hM : Tendsto M l atTop)
    (herr : Tendsto (fun x => (N x:ℝ)^2 / Real.sqrt (M x)) l (𝓝 0))
    {g : ℕ → ℕ → ℝ} (hg : UpperZero (lagAverage g))
    {b : ℝ} (hb : b < exchangeFloor d a / 6) :
    ∀ᶠ T in atTop, ∀ᶠ x in l, b ≤ lagAverage (observed q (N x)) T (M x) -
      lagAverage g T (M x) := by
  obtain ⟨c,hc,hc'⟩ := exists_between hb
  filter_upwards [hg (c-b) (sub_pos.mpr hc),eventually_ge_atTop (1:ℕ)] with T hgT hT
  have he : Tendsto (fun x => (N x:ℝ)^2*T/Real.sqrt (M x)) l (𝓝 0) := by
    simpa only [div_mul_eq_mul_div,zero_mul] using herr.mul_const (T:ℝ)
  filter_upwards [wide ha₁ ha hh ht hn hN (hM.eventually (eventually_ge_atTop 1))
    (Eventually.of_forall fun _ => hT) he hc',hM.eventually hgT] with x hx hy
  linarith only [hx,hy]

include ha₁ ha in
/-- For instance, take `N⁶` blocks of length `N²` at physical times `N³ t`.
The hierarchy of cutoffs in this statement is part of the conclusion. -/
theorem window_gap (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1)
    (h : GrowthMode μ Z) {b : ℝ} (hb : b < exchangeFloor d a / 6) :
    ∀ᶠ T in atTop, ∀ᶠ N in atTop, b ≤ lagAverage (observed q N) T (N^6) -
      lagAverage h.squareCov T (N^6) := by
  refine gap_of_wide ha₁ ha hh ht hn (N:=id) tendsto_id (M:=fun N => N^6)
    (tendsto_pow_atTop (by norm_num)) ?_ h.averaged_square_small hb
  refine (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  rw [Pi.inv_apply,id,Nat.cast_pow,show (N:ℝ)^6 = ((N:ℝ)^3)^2 by ring,Real.sqrt_sq (by positivity)]
  field_simp

end Kpz.ModeExclusion.Microscopic
