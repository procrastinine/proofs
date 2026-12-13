import Kpz.Headline.TraceWindow
import Kpz.Headline.TraceWeak

/-!
# A limiting measure for the physical rectangular rows

A single cluster law suffices for all tests, including coincident labels.
Removing the initial momentum packet gives the exact product isometry for
distinct rapidities and the annular Gram estimate. Neither assertion needs
an a priori symmetry of the limiting cut.
-/

noncomputable section

open Real Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory ComplexConjugate

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.LaxFamily Kpz.Transport Kpz.Rows.Gate
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock Kpz.Profile.UniformColour.Certificate.Clock.Data

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}
  {d n m : ℕ} [NeZero d] {S : Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {J : JointRows hS q Q κ}

abbrev Label (d : ℕ) := Fin (d-1) × ℝ × ℝ
abbrev RowSpace (d : ℕ) := Views (Label d)

def field (y : RowSpace d) (a : Fin (d-1)) (z : ℝ × ℝ) : ℂ := Views.value y (a,z)

omit [NeZero d] in
lemma field_unit (y : RowSpace d) (a : Fin (d-1)) (z : ℝ × ℝ) : ‖field y a z‖ = 1 :=
  Views.value_unit y _

omit [NeZero d] in
lemma field_measurable (a : Fin (d-1)) (z : ℝ × ℝ) :
    Measurable (fun y : RowSpace d => field y a z) :=
  (Views.value_continuous _).measurable

abbrev State (J : JointRows hS q Q κ) :=
  Views.Cluster (fun N => packetMeasure ⊗ₘ chartKernel κ N) Prod.fst packetMeasure
    (fun N y (i : Label d) => modes J N y i.1 i.2)

private lemma eval_of_joint {X : Type*} [MeasurableSpace X] (f : X → ℝ × ℝ → ℂ)
    (hm : Measurable (fun z : X × (ℝ × ℝ) => f z.1 z.2)) (p : ℝ × ℝ) :
    Measurable (fun y => f y p) := hm.comp measurable_prodMk_right

lemma modes_eval (J : JointRows hS q Q κ) (N : ℝ) (i : Label d) :
    Measurable fun y => modes J N y i.1 i.2 :=
  eval_of_joint (fun y z => modes J N y i.1 z) (modes_measurable J N i.1) i.2

lemma modes_eval_unit (J : JointRows hS q Q κ) (N : ℝ) (y : ℝ × Ω) (i : Label d) :
    ‖modes J N y i.1 i.2‖ = 1 :=
  modes_unit J N y _ _

variable [IsMarkovKernel κ]

private lemma packet_fst (κ : Kernel ℝ Ω) [IsMarkovKernel κ] (N : ℝ) :
    (packetMeasure ⊗ₘ chartKernel κ N).map Prod.fst = packetMeasure :=
  Measure.fst_compProd packetMeasure (chartKernel κ N)

theorem state_exists (J : JointRows hS q Q κ) : Nonempty (State J) :=
  Views.compact measurable_fst (packet_fst κ) (modes_eval J) (modes_eval_unit J)

namespace State

variable (C : State J)

theorem cylinder (s : Fin m → Label d) {f : (Fin m → ℂ) → ℝ} (hf : Continuous f)
    {g : ℝ → ℝ} (hg : Integrable g momentumMeasure) :
    Tendsto (fun N => ∫ y, g y.1 * f (fun j => modes J N y (s j).1 (s j).2)
      ∂momentumMeasure ⊗ₘ chartKernel κ N) C.W
      (𝓝 (∫ y, g (Views.momentum y) * f (fun j => Views.value y (s j)) ∂C.ν)) := by
  have ht := C.cut_integrals measurable_fst (packet_fst κ) (modes_eval J) (modes_eval_unit J)
    s hf hg
  simp only [← Measure.withDensity_compProd cutWeight_measurable,packet_unweight] at ht
  exact ht

theorem cylinders (s : Fin m → Label d) {f : (Fin m → ℂ) → ℝ} (hf : Continuous f)
    {l : ℝ} (hl : 0 < l) (H : ℝ) :
    Tendsto (fun N => ∫ y in shell Prod.fst l H, f (fun j => modes J N y (s j).1 (s j).2)
      ∂momentumMeasure ⊗ₘ chartKernel κ N) C.W
      (𝓝 (∫ y in shell Views.momentum l H, f (fun j => Views.value y (s j)) ∂C.ν)) := by
  have ht := C.windows measurable_fst (packet_fst κ) (modes_eval J) (modes_eval_unit J)
    s hf hl H
  simp only [← Measure.withDensity_compProd cutWeight_measurable,packet_unweight] at ht
  exact ht

private def testDistance (L M : List (Fin m)) (z : Fin m → ℂ) :=
  ‖1 - ∏ i : Fin m, if i ∈ L then z i else if i ∈ M then conj (z i) else (1:ℂ)‖^2

private lemma test_continuous (L M : List (Fin m)) : Continuous (testDistance L M) := by
  unfold testDistance
  refine (continuous_const.sub (continuous_finsetProd _ fun i _ => ?_)).norm.pow 2
  by_cases hl : i ∈ L
  · simp only [hl,ite_true]
    exact continuous_apply _
  by_cases hj : i ∈ M
  · simp only [hl,hj,ite_false,ite_true]
    exact continuous_star.comp (continuous_apply _)
  simp only [hl,hj,ite_false]
  exact continuous_const

/-- The extension away from zero can be specified after identifying all
the row costs. The Fourier convention fixes the sign at zero. -/
structure Based (D : Cut (RowSpace d)) : Prop where
  measure : D.ν = C.ν
  initial : D.p 0 = fun y => -Views.momentum y

namespace Based

variable {C} {D : Cut (RowSpace d)} (h : Based C D)

include h

omit [IsMarkovKernel κ] in
lemma measurable : Measurable (D.p 0) := by
  rw [h.initial]
  exact Views.momentum_measurable.neg

omit [IsMarkovKernel κ] in
lemma shells (l H : ℝ) : shell (D.p 0) l H = shell Views.momentum l H := by
  simp [shell,h.initial]

omit [IsMarkovKernel κ] in
lemma nonzero : ∀ᵐ y ∂D.ν, D.p 0 y ≠ 0 := by
  rw [h.initial,h.measure]
  simpa using C.nonzero

omit [IsMarkovKernel κ] in
lemma unit_cost : UnitCost D := by
  rw [UnitCost,h.measure,h.initial]
  exact C.cost

omit [IsMarkovKernel κ] in
lemma finite (l H : ℝ) (hl : 0 < l) (_ : 0 < H) :
    IntegrableOn (fun _ => (1:ℝ)) (shell (D.p 0) l H) D.ν := by
  rw [h.shells,h.measure]
  exact C.finite_shell hl H

theorem localRows : LocalRows J C.W D field := by
  intro m a r L M _ _ _ l H hl _
  rw [h.measure,h.shells]
  exact C.cylinders (fun j => (a j,(r j).r,(r j).v)) (test_continuous L M) hl H

theorem isometry (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0) :
    Isometry D field Q := by
  let := C.proper
  exact h.localRows.isometry_on_shells C.large hh ht hq h.measurable h.finite h.nonzero
    field_measurable field_unit

theorem gram (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0) :
    Gram D field (d/2) := by
  let := C.proper
  exact h.localRows.gram_on_shells C.large hh ht hq h.finite field_measurable field_unit

end Based

end State

end Kpz.Headline.Static

