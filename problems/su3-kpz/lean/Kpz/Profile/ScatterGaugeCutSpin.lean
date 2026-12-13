import Kpz.Profile.ScatterGaugeViews
import Kpz.Profile.ScatterGaugeInvariantMean

/-!
# Matrix charge seen at a cut

A cut in a permutation of the original list has a traceless
anti-Hermitian matrix charge. Its projections on the colour basis
are the scalar charges used in the spectral comparison.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Matrix MeasureTheory ProbabilityTheory Kpz.Rows.Gate Kpz.LaxFamily Kpz.Fibre Kpz.Transport
open scoped ComplexConjugate ProbabilityTheory
namespace Kpz.Profile.Gauge
open Scatter Cut

variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
  {ι : Type} [Fintype ι] [DecidableEq ι] {l : ι → RowLabel}
  {A B L M X Y C Z : List ι} {N R : ℝ}
open scoped Matrix.Norms.L2Operator

namespace View

variable (F : View d l L) {b : ι → ℕ}

def cutSpin (b : ι → ℕ) (p : ι → Plane (Fin d)) :=
  (F.right.map fun i => spin (planeLaws d b i) (l i) (F.act p i)).sum

lemma continuous_spin (b : ι → ℕ) (hs : Separated l L) : Continuous (F.cutSpin b) := by
  have hc := (F.regular (planeLaws_invariant d b) hs).1
  unfold cutSpin
  generalize F.right = W
  induction W with
  | nil => exact continuous_const
  | cons i W ih =>
    exact ((spin_continuous (planeLaws d b i) (l i)).comp
      ((continuous_apply i).comp hc)).add ih

lemma balanced_spin (hb : ∀ i, b i ≤ d) (hs : Separated l L) :
    ∀ᵐ p ∂Measure.pi (planeLaws d b), Balanced (F.cutSpin b p) := by
  have hm := (F.regular (planeLaws_invariant d b) hs).2
  filter_upwards [hm.quasiMeasurePreserving.ae (planeLaws_rank hb)] with p hp
  unfold cutSpin
  generalize F.right = W
  induction W with
  | nil => exact Balanced.zero
  | cons i W ih => exact (spin_balanced (hb i) _ (hp i) (l i)).add ih

lemma colour_spin (hb : ∀ i, b i ≤ d) (ht : trace Q = 0) (p : ι → Plane (Fin d)) :
    colour Q (F.cutSpin b p) = F.scalar Q p := by
  unfold cutSpin scalar charge
  generalize F.right = W
  induction W with
  | nil => exact map_zero _
  | cons i W ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,map_add,ih,
      planeLaws,spin_colour ht (hb i)]
    rfl

lemma scalar_continuous (Q : Matrix (Fin d) (Fin d) ℂ) (hs : Separated l L) :
    Continuous (F.scalar Q) := by
  exact (continuous_charge l Q F.right).comp
    (F.regular (planeLaws_invariant d (fun _ => 0)) hs).1

end View

end Kpz.Profile.Gauge
