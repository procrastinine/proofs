import Kpz.ThermalCorrected.MemorySymbols

/-!
# The response of a long sweep to third order

The unknown cubic logarithm disappears under the partial trace.
The exact third order response therefore requires only the first
two logarithms of a product, for every pattern of severed edges.
-/

noncomputable section
namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Matrix Complex PowerSeries
open scoped Kronecker Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι α : Type} [Fintype α] [DecidableEq α]
    {F : Cartesian.Family ι (Mat α)} {t : Finset ι} {r m l n s p L : ℕ}
open Cartesian Conjugation

open Kpz.Yangian.Corrected.Symmetric.Rotation
open Metric Ring
variable [Nonempty α] {K b : ℝ} {z : ℂ}


def sweepResponse (U : F.Intervals t L K p s) (o : ℕ → ℕ) (l n : ℕ) (z : ℂ) :=
  inverse (U.analyticSweep o l n z) * axis (spin s) α * U.analyticSweep o l n z

variable (U : F.Intervals t L K p s) (hb : Disc (budget L K) b)

lemma sweep_value (hz : ‖z‖ < b) (o : ℕ → ℕ) (hl : l ≤ n) :
    sweepResponse U o l n z =
      act (U.sweepAt hb hz o l n) (jointAux α s) 2 := by
  rw [sweepResponse,U.analytic_value hb hz o hl,inverse_unit]
  rfl

include hb
lemma sweep_unit (o : ℕ → ℕ) (hl : l ≤ n) (z : ℂ) (hz : ‖z‖ < b) :
    IsUnit (U.analyticSweep o l n z) := by
  rw [U.analytic_value hb hz o hl]
  exact Units.isUnit _

lemma sweep_diff (o : ℕ → ℕ) (hl : l ≤ n) :
    DifferentiableOn ℂ (sweepResponse U o l n) (ball 0 b) := by
  have h := U.analytic_diff hb o hl
  exact ((h.inverse (fun z hz => sweep_unit U hb o hl z (by simpa [mem_ball] using hz))).mul
    (differentiableOn_const _)).mul h

theorem sweep_coefficients (h : F.Tested t r) (hs : 0 < s)
    (o : ℕ → ℕ) (ho : ∀ j, o j+1 ≤ L) (hl : l ≤ n)
    {P : Mat α} (hp : ∀ i, Commute P (Q F.S l n i)) :
    let Q := Q F.S l n
    let Z := F.corrected (F.retained t o) l n
    let v := (s:ℂ)*(s+2)/12
    let V := variance (state P) Q
    ∃ X : PowerSeries (PairM (SymIdx 2 s) α),
      Jet (Doublet.order p s) (sweepResponse U o l n) X ∧
      coeff 0 X = axis (spin s) α ∧
      contract P (coeff 1 X) = 0 ∧ trL (coeff 1 X) = 0 ∧
      contract P (coeff 2 X) = (-4*V/(s:ℂ)^2) • spin s 2 ∧
      trL (coeff 2 X) = (4*v/(s:ℂ)^2) • Q 2 ∧
      trL (coeff 3 X) = (8*v/(s:ℂ)^3) • Z 2 := by
  let M := F.seriesAt t s o l n
  let Y := axis (spin s) α
  have hh := symbols_long h hs o hl
  have hm : IsUnit M := PowerSeries.isUnit_iff_constantCoeff.mpr
    (by rw [← coeff_zero_eq_constantCoeff_apply,hh.initial];exact isUnit_one)
  let X := inverse M * C Y * M
  have hc : Conjugation.Carries M X Y := by
    refine ⟨hh.initial,?_⟩
    unfold X
    rw [← mul_assoc,← mul_assoc,mul_inverse_cancel _ hm,one_mul]
  have hj := U.analytic_jet hb h hs o ho hl
  have hi := hj.reciprocal hb.positive (U.analytic_diff hb o hl)
    (sweep_unit U hb o hl) (inverse_mul_cancel M hm)
  refine ⟨X,(hi.mul (Jet.const _)).mul hj,hc.zero,?_⟩
  exact trace_coefficients hc (F.total_cartesian hl) (F.corrected_vector _ hl)
    hh.first hh.second hp

end Kpz.ThermalTransport.FiniteRow.SpinMoment

