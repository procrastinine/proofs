import Kpz.ModeExclusion.PulseMeasurable

/-!
# Measurable costs for spin and scalar pulses
-/
noncomputable section

open Matrix Finset Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre
open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.LaxFamily
open scoped InnerProductSpace

namespace Kpz.ModeExclusion.Quantum

variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d}
  {T U : Hs d →L[ℂ] Hs d} {A B : Fin n → Hs d}
open MeasureTheory
open Kpz.ModeExclusion.Poisson
open scoped NNReal
variable {X : Type} [MeasurableSpace X] {F : Collection X S}

lemma spread_continuous (d k : ℕ) [NeZero d] :
    Continuous (fun x : Hs d => spread k x) := by
  unfold spread cutMean
  exact (continuous_const (y := (k:ℂ)⁻¹)).smul
    (continuous_finsetSum (range k) fun i _ => (Sh (d:=d) i).continuous)

lemma edge_continuous (k m L : ℕ) (x : Fin n → Hs d) :
    Continuous (edgePair k m L x) :=
  ((edgePair k m L x).mkContinuous ‖x‖ (edgePair_norm k m L x)).continuous

variable {α : Type*} [MeasurableSpace α]

lemma field_measurable {f : α → Fin n → Hs d}
    (hf : ∀ i, StronglyMeasurable (fun x => f x i)) (k : ℕ) (c : ℂ) :
    StronglyMeasurable (fun x => field k c (f x)) := by
  let u (i : Fin n) (x : Hs d) (j : Fin n) := if i = j then c • spread k x else 0
  have hu (i : Fin n) : Continuous (u i) := by
    apply continuous_pi
    intro j
    by_cases hij : i = j
    · simp only [u,ite_eq_left hij]
      exact (continuous_const (y:=c)).smul (spread_continuous d k)
    · simp only [u,ite_eq_right hij]
      exact continuous_const
  have hh : StronglyMeasurable (∑ i : Fin n, fun x => u i (f x i)) :=
    univ.stronglyMeasurable_sum fun i _ => (hu i).comp_stronglyMeasurable (hf i)
  convert hh using 1
  funext x j
  simp [field,Finset.sum_apply,u]

namespace Collection

variable {ht : SpinRow S T A} {hc : ∀ z, Commute T (F.row z)}
    {k m L : ℕ} {r : ℝ}

omit [MeasurableSpace X] in
lemma assembly_spin (F : Collection X S) (ht : SpinRow S T A)
    (hc : ∀ z, Commute T (F.row z)) (k m L : ℕ) (r : ℝ) (Y : TraceSpace d) (l : List X) :
    (F.assembly ht hc k m L r Y).spin l = price k r (F.spin l) := rfl

omit [MeasurableSpace X] in
lemma assembly_error (F : Collection X S) (ht : SpinRow S T A)
    (hc : ∀ z, Commute T (F.row z)) (k m L : ℕ) (r : ℝ) (Y : TraceSpace d) (l : List X) :
    (F.assembly ht hc k m L r Y).remainder l =
      discrepancy (F.valid_word l).regular A (F.spin l) k m L r Y := rfl

theorem MeasurableFields.costs (h : F.MeasurableFields) (ht : SpinRow S T A)
    (hc : ∀ z, Commute T (F.row z)) (k m L : ℕ) (r : ℝ) (Y : Hs d)
    {C : ℝ} (hb : ∀ z, ‖field k (2*((n:ℂ)/r)) (F.cut z)‖ ≤ C) :
    (F.assembly ht hc k m L r (observe d Y)).MeasurableCosts := by
  have hC (j : ℕ) := field_measurable (f := fun x => F.spin (rows j x))
    (fun i => h.cut_at i j) k (2*((n:ℂ)/r))
  refine ⟨fun j => ?_,fun j => ?_,C,fun z => ?_⟩
  · exact ((hC j).norm.measurable.pow_const (2:ℕ))
  · have he := (edge_continuous k m L (field k ((n:ℂ)/r) A)).comp_stronglyMeasurable (hC j)
    have hv := (observe d).continuous.comp_stronglyMeasurable (h.action Y j)
    simp_rw [assembly_error,discrepancy,Regular.act_observe]
    exact ((hv.sub (stronglyMeasurable_const (b:=observe d Y))).sub he).norm.measurable
  · change ‖field k (2*((n:ℂ)/r)) (F.spin [z])‖ ≤ C
    rw [F.spin_single]
    exact hb z

end Collection

end Kpz.ModeExclusion.Quantum
