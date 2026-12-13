import Kpz.Profile.ScatterGaugePolarization
import Kpz.Profile.ScatterGaugeCutSpin

/-!
# Correlations from averages over colour directions

A finite list of views may include different times and different
positions. An observation integrates a zero-sum test against the
corresponding suffix spins. This recovers both a block observable
and a weighted average of differences of cuts.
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

variable {α β : Type} [Fintype α] [Fintype β]
  {b : ι → ℕ} {u : α → ℝ} {v : β → ℝ} (F : α → View d l L) (G : β → View d l L)

def observed (F : α → View d l L) (b : ι → ℕ) (u : α → ℝ) (p : ι → Plane (Fin d)) :=
  mix u fun i => (F i).cutSpin b p

lemma observed_continuous (b : ι → ℕ) (u : α → ℝ) (hs : Separated l L) :
    Continuous (observed F b u) :=
  continuous_finsetSum _ fun i _ => ((F i).continuous_spin b hs).const_smul (u i)

lemma observed_balanced (hb : ∀ i, b i ≤ d) (u : α → ℝ) (hs : Separated l L) :
    ∀ᵐ p ∂Measure.pi (planeLaws d b), Balanced (observed F b u p) := by
  filter_upwards [ae_all_iff.mpr (fun i => (F i).balanced_spin hb hs)] with p hp
  exact Balanced.sum fun i => (hp i).smul _

lemma observed_colour (hb : ∀ i, b i ≤ d) (u : α → ℝ) (ht : trace Q = 0)
    (p : ι → Plane (Fin d)) :
    colour Q (observed F b u p) = mix u (fun i => (F i).scalar Q p) := by
  simp only [observed,mix,map_sum,map_smul,fun i => (F i).colour_spin hb ht]

def spatialPair (F G : View d l L) (b : ι → ℕ) (Q : Matrix (Fin d) (Fin d) ℂ) :=
  ∫ p, (F.scalar Q p - G.scalar Q p)^2 ∂Measure.pi (planeLaws d b)

lemma integral_pair (hb : ∀ i, b i ≤ d) (hu : ∑ i, u i = 0) (hv : ∑ j, v j = 0)
    (ht : trace Q = 0) (hs : Separated l L) :
    (∫ p, colour Q (observed F b u p) * colour Q (observed G b v p)
      ∂Measure.pi (planeLaws d b)) =
      polarized u v (fun i j => spatialPair (F i) (G j) b Q) := by
  simp_rw [observed_colour _ hb _ ht]
  exact scalar_covariance hu hv (continuous_pi fun i => (F i).scalar_continuous Q hs)
    (continuous_pi fun j => (G j).scalar_continuous Q hs)

theorem expectation (hS : IsDefiningSU S) (hb : ∀ i, b i ≤ d)
    (hu : ∑ i, u i = 0) (hv : ∑ j, v j = 0) (hs : Separated l L) :
    (∫ p, averageTrace S (observed F b u p * observed G b v p)
      ∂Measure.pi (planeLaws d b)) =
      (∑ k, polarized u v (fun i j => spatialPair (F i) (G j) b (probe S k))) / n := by
  let μ := Measure.pi (planeLaws d b)
  let H := fun k p => colour (probe S k) (observed F b u p) *
    colour (probe S k) (observed G b v p)
  have hi (k) : Integrable (H k) μ := by
    let c := (colour (probe S k)).continuous
    exact Coherent.integrable_cont
      ((c.comp (observed_continuous F b u hs)).mul (c.comp (observed_continuous G b v hs)))
  calc
    _ = ∫ p, (∑ k, H k p)/n ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [observed_balanced F hb u hs] with p hp
      exact colour_average hS hp.skew hp.traceless _
    _ = _ := by
      rw [integral_div,integral_finsetSum _ (fun k _ => hi k)]
      congr 1
      exact Finset.sum_congr rfl (fun k _ => integral_pair F G hb hu hv (probe_trace _ _) hs)

theorem variance (hS : IsDefiningSU S) (hb : ∀ i, b i ≤ d)
    (hu : ∑ i, u i = 0) (hs : Separated l L) :
    (∫ p, ‖observed F b u p‖^2 ∂Measure.pi (planeLaws d b)) ≤
      2*S.V.cT * ∑ k, polarized u u (fun i j => spatialPair (F i) (F j) b (probe S k)) := by
  let μ := Measure.pi (planeLaws d b)
  let H := fun k p => (colour (probe S k) (observed F b u p))^2
  have hi (k) : Integrable (H k) μ := Coherent.integrable_cont
    (((colour (probe S k)).continuous.comp (observed_continuous F b u hs)).pow 2)
  have hj : Integrable (fun p => 2*S.V.cT * ∑ k, H k p) μ :=
    (integrable_finsetSum _ (fun k _ => hi k)).const_mul _
  calc
    _ ≤ ∫ p, 2*S.V.cT * ∑ k, H k p ∂μ := by
      refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hj ?_
      filter_upwards [observed_balanced F hb u hs] with p hp
      exact colour_dominates hS hp.skew hp.traceless
    _ = _ := by
      rw [integral_const_mul,integral_finsetSum _ (fun k _ => hi k)]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [H,sq]
      exact integral_pair F F hb hu hu (probe_trace _ _) hs

end View
end Kpz.Profile.Gauge
