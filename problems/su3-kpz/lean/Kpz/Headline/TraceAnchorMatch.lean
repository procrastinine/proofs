import Kpz.Headline.TraceAdjacent
import Kpz.Headline.TracePositiveWave
import Kpz.Profile.ScatterGaugeDyadicVector

/-!
# Matching a spatial test under the momentum change of variables

On every sample without a mismatch the product of the rounded quantum
rows is exactly the product of the rows evaluated in the continuous
spectral chart. Only the unmatched intensity contributes to the measure
of the exception.
-/

noncomputable section

open Real Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ComplexConjugate NNReal ProbabilityTheory

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock Kpz.Profile.UniformColour.Certificate.Clock.Data
open Kpz.Profile.Gauge Kpz.LaxFamily

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [Nonempty X] {D : Cut Ω} {d : ℕ} [NeZero d] [NeZero (d-1)]
  {Q q : Matrix (Fin d) (Fin d) ℂ}
  {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {u : SignedLaw X}
  {A P T : Ω → ℝ} {κ : Kernel ℝ Y} [IsMarkovKernel κ]
  {n : ℕ} {S : Setting n d} {hS : IsDefiningSU S}
  {J : JointRows hS q Q κ}


namespace Anchor

open Kpz.Profile.Cut.JointRows

open Kpz.Transport Kpz.Rows.Gate

variable {C : Cutoff} {b e N : ℝ}

omit [NeZero (d-1)] [IsMarkovKernel κ] in
lemma lift_space (J : JointRows hS q Q κ) (N x : ℝ) (y : ℝ × Y) :
    J.dynamics N x 0 (liftChart N y) = translation x N y.1 := by
  simp only [dynamics,zero_mul,add_zero,Angle.unit,translation,UniformColour.phase,
    show (liftChart N y).1 = chart N y.1 from rfl]
  rw [mul_comm Complex.I]
  rw [show x * (-(N^2)*chart N y.1) = -(x*N^2 * chart N y.1) by ring]

lemma exception (Q : Matrix (Fin d) (Fin d) ℂ) (w : Cell.Window C d b e N) (x : ℝ) :
    let v := w.distribution Q zero_lt_one (le_refl (16*d*b)) x 0
    (sampleLaw v.r v.ν).real (excluded v.W ∅) ≤
      (16*d*b*((1+|x|+|(0:ℝ)|)/e)^6)/N := by
  intro v
  refine (sample_excluded _ _ v.marks.unmatched MeasurableSet.empty).trans ?_
  rw [measureReal_empty,mul_zero,add_zero]
  exact v.marks.unmatched_le

set_option maxHeartbeats 1000000 in
omit [IsMarkovKernel κ] in
lemma product_match (J : JointRows hS q Q κ) (w : Cell.Window C d b e N) (x : ℝ)
    (s : Sample (Cell.Mark d)) :
    let v := w.distribution Q zero_lt_one (le_refl (16*d*b)) x 0
    let h := strip (modes_measurable J N) (modes_unit J N) w x 0
    s ∉ excluded v.W ∅ → ∀ y, J.productDynamics v s (liftChart N y) =
      sampleProduct (h.G y) s := by
  intro v h hs y
  unfold productDynamics sampleProduct
  apply Finset.prod_congr rfl
  intro i hi
  have hw : s.2 i ∉ v.W :=
    fun hi' => hs (Or.inl ⟨i,Finset.mem_range.mp hi,hi'⟩)
  rw [marked,JointRows.field]
  by_cases ha : s.2 i ∈ v.A
  · rw [ite_eq_left ha]
    by_cases hp : s.2 i ∈ v.P
    · rw [h.forward _ ((v.matched _ hw).mp ha) hp y,signed,ite_eq_left ((v.idx_sign _ ha).mpr hp)]
      rfl
    rw [h.backward _ ((v.matched _ hw).mp ha) hp y,signed,ite_eq_right (mt (v.idx_sign _ ha).mp hp)]
    rfl
  rw [ite_eq_right ha,h.skipped _ (mt (v.matched _ hw).mpr ha)]

omit [NeZero (d-1)] in
lemma pulled {U : ℝ × Y → ℂ} {g : ℝ × Y → ℂ} (J : JointRows hS q Q κ)
    (hn : 0 < N) (x : ℝ)
    (hm : Measurable g) (he : ∀ y, g (liftChart N y) = U y)
    (hi : Integrable (cutDensity (J.dynamics N x 0) g) (brillouin ⊗ₘ κ)) :
    Integrable (fun y => ‖U y-translation x N y.1‖^2)
      (momentumMeasure ⊗ₘ chartKernel κ N) ∧
      (∫ y, ‖U y-translation x N y.1‖^2 ∂momentumMeasure ⊗ₘ chartKernel κ N) =
        cutVariance N κ (J.dynamics N x 0) g := by
  let H := fun p => ‖J.dynamics N x 0 p-g p‖^2
  have hd : Measurable (J.dynamics N x 0) := by
    unfold dynamics Angle.unit
    simp only [zero_mul,add_zero]
    fun_prop
  have hg : Measurable H := (hd.sub hm).norm.pow_const _
  have he' : (fun y => ‖U y-translation x N y.1‖^2) = (fun y => H (liftChart N y)) := by
    funext y
    dsimp only [H]
    rw [lift_space,he,norm_sub_rev]
  rw [he',chart_integrable κ hn hg,chart_integral κ hn hg]
  refine ⟨hi.div_const _,?_⟩
  rw [cutVariance,←integral_div]
  rfl

omit [Nonempty X] in
private lemma fixed_measurable {f : ℝ × Y → X → ℂ} (hm : Measurable (Function.uncurry f))
    (s : Sample X) : Measurable (fun y => sampleProduct (f y) s) :=
  (joint_sampleProduct hm).comp
    ((measurable_const (a := s)).prodMk (measurable_id (α := ℝ × Y)))

set_option maxHeartbeats 1000000 in
lemma variance (J : JointRows hS q Q κ) (w : Cell.Window C d b e N)
    (hn : 0 < N) (x : ℝ) (s : Sample (Cell.Mark d)) :
    let v := w.distribution Q zero_lt_one (le_refl (16*d*b)) x 0
    let h := strip (modes_measurable J N) (modes_unit J N) w x 0
    let f := fun y => ‖sampleProduct (h.G y) s-translation x N y.1‖^2
    s ∉ excluded v.W ∅ →
    Integrable (cutDensity (J.dynamics N x 0) (J.productDynamics v s)) (brillouin ⊗ₘ κ) →
    Integrable f (momentumMeasure ⊗ₘ chartKernel κ N) ∧
      (∫ y, f y ∂momentumMeasure ⊗ₘ chartKernel κ N) =
        cutVariance N κ (J.dynamics N x 0) (J.productDynamics v s) := by
  intro v h f hs hi
  exact pulled J hn x (fixed_measurable (J.marked_measurable v) s) (product_match J w x s hs) hi

end Anchor

end Kpz.Headline.Static

